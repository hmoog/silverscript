mod common;

use kaspa_consensus_core::hashing::sighash::{SigHashReusedValuesUnsync, calc_schnorr_signature_hash};
use kaspa_consensus_core::hashing::sighash_type::SigHashType;
use kaspa_consensus_core::tx::{
    PopulatedTransaction, ScriptPublicKey, Transaction, TransactionId, TransactionInput, TransactionOutpoint, TransactionOutput,
    UtxoEntry, VerifiableTransaction,
};
use kaspa_txscript::caches::Cache;
use kaspa_txscript::{EngineCtx, EngineFlags, TxScriptEngine};
use kaspa_txscript_errors::TxScriptError;
use silverscript_abi::{ArtifactValue, SilAbiArtifact};
use silverscript_lang::compiler::CompileOptions;
use slh_dsa::signature::Signer;
use slh_dsa::{Sha2_128f, SigningKey};

use common::{assert_verify_like_error, bytecode, compile_contract, encode_single_entry_sig_script};

/// The input of [`spend_of`]'s transaction that runs the contract.
const INPUT: usize = 1;

/// A transaction of two inputs and two outputs whose inputs spend coins of `compiled`, with the entries they spend.
fn spend_of(compiled: &SilAbiArtifact) -> (Transaction, Vec<UtxoEntry>) {
    let script = ScriptPublicKey::new(0, bytecode(compiled).into());
    let inputs = (0..2u32)
        .map(|index| {
            TransactionInput::new(
                TransactionOutpoint { transaction_id: TransactionId::from_bytes([index as u8 + 1; 32]), index },
                vec![],
                u64::from(index),
                0,
            )
        })
        .collect();
    let outputs = vec![
        TransactionOutput { value: 400, script_public_key: script.clone(), covenant: None },
        TransactionOutput { value: 500, script_public_key: script.clone(), covenant: None },
    ];
    let tx = Transaction::new(1, inputs, outputs, 0, Default::default(), 0, vec![]);
    let entries = vec![UtxoEntry::new(600, script.clone(), 0, false, None), UtxoEntry::new(700, script, 0, false, None)];
    (tx, entries)
}

/// The hash a signature of the input [`INPUT`] signs for `hash_type`.
fn signing_hash(tx: &Transaction, entries: &[UtxoEntry], hash_type: u8) -> [u8; 32] {
    let populated = PopulatedTransaction::new(tx, entries.to_vec());
    let hash_type = SigHashType::from_u8(hash_type).expect("a valid hash type");
    calc_schnorr_signature_hash(&populated, INPUT, hash_type, &SigHashReusedValuesUnsync::new()).as_bytes()
}

/// The bytes of a hexadecimal text, which may be spread over several lines.
fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text.bytes().filter(|byte| !byte.is_ascii_whitespace()).collect();
    digits.chunks(2).map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).expect("hexadecimal digits")).collect()
}

/// Runs the input [`INPUT`] with `args` for the contract's entry, with the post-quantum opcodes switched on.
fn execute(
    compiled: &SilAbiArtifact,
    mut tx: Transaction,
    entries: Vec<UtxoEntry>,
    args: &[ArtifactValue],
) -> Result<(), TxScriptError> {
    tx.inputs[INPUT].signature_script = encode_single_entry_sig_script(compiled, args).expect("signature script builds");
    let populated = PopulatedTransaction::new(&tx, entries);
    let cache = Cache::new(0);
    let reused = SigHashReusedValuesUnsync::new();
    let mut vm = TxScriptEngine::from_transaction_input(
        &populated,
        &tx.inputs[INPUT],
        INPUT,
        populated.utxo(INPUT).expect("the input has an entry"),
        EngineCtx::new(&cache).with_reused(&reused).with_pq_opcodes(true),
        EngineFlags::default(),
    );
    vm.execute()
}

#[test]
fn op_sig_hash_pushes_the_signing_hash_of_its_input() {
    for hash_type in [0x01u8, 0x02, 0x04, 0x81, 0x82, 0x84] {
        let source = format!(
            r#"
                contract SigningHash() {{
                    entry main(byte[32] expected) {{
                        byte hash_type = {hash_type};
                        require(OpSigHash(hash_type) == expected);
                    }}
                }}
            "#
        );
        let compiled = compile_contract(&source, &[], CompileOptions::default()).expect("OpSigHash compiles");
        let (tx, entries) = spend_of(&compiled);
        let hash = signing_hash(&tx, &entries, hash_type);

        execute(&compiled, tx.clone(), entries.clone(), &[hash.to_vec().into()])
            .unwrap_or_else(|err| panic!("hash type {hash_type:#04x}: {err:?}"));

        let mut other = hash;
        other[0] ^= 1;
        let err = execute(&compiled, tx, entries, &[other.to_vec().into()]).expect_err("another hash is refused");
        assert_verify_like_error(err);
    }
}

#[test]
fn op_sphincs_verifies_a_signature_of_the_signing_hash() {
    let key = SigningKey::<Sha2_128f>::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
    let public_key = key.as_ref().to_bytes().to_vec();
    // The parameter set 2 is SLH-DSA-SHA2-128f.
    let source = r#"
        contract Sphincs(byte[] public_key) {
            entry main(byte[] signature) {
                byte hash_type = 1;
                require(OpSphincs(signature, OpSigHash(hash_type), public_key, 2));
            }
        }
    "#;
    let compiled = compile_contract(source, &[public_key.into()], CompileOptions::default()).expect("OpSphincs compiles");
    let (tx, entries) = spend_of(&compiled);
    let hash = signing_hash(&tx, &entries, 0x01);
    let mut signature = key.sign(&hash).to_bytes().to_vec();

    execute(&compiled, tx.clone(), entries.clone(), &[signature.clone().into()]).expect("the signature is accepted");

    signature[0] ^= 1;
    let err = execute(&compiled, tx, entries, &[signature.into()]).expect_err("a changed signature is refused");
    assert_verify_like_error(err);
}

#[test]
fn op_wots_c_verifies_a_signature() {
    // Rusty Kaspa's test vector of the opcode: a signature of the message hash 0x20..0x3f.
    let public_key = hex("483f556a4437a2e787aa176adfe9d60042261dbb1905e5d5000fac39a11a0d0c");
    let mut signature = hex(include_str!("pq_opcodes/wots-c-signature.hex"));
    let msg_hash: Vec<u8> = (0x20..0x40).collect();
    let source = r#"
        contract WotsC(byte[32] public_key) {
            entry main(byte[1728] signature, byte[32] msg_hash) {
                require(OpWotsC(signature, msg_hash, public_key));
            }
        }
    "#;
    let compiled = compile_contract(source, &[public_key.into()], CompileOptions::default()).expect("OpWotsC compiles");
    let (tx, entries) = spend_of(&compiled);

    execute(&compiled, tx.clone(), entries.clone(), &[signature.clone().into(), msg_hash.clone().into()])
        .expect("the signature is accepted");

    signature[32] ^= 1;
    let err = execute(&compiled, tx, entries, &[signature.into(), msg_hash.into()]).expect_err("a changed signature is refused");
    assert_verify_like_error(err);
}

#[test]
fn the_post_quantum_opcodes_check_their_arguments_and_results() {
    let invalid = [
        ("hash type", "require(OpSigHash(false).length == 32);", "argument 'hash_type' expects byte, got bool"),
        ("signing hash size", "byte[31] value = OpSigHash(1);", "variable 'value' expects byte["),
        (
            "message hash",
            "require(OpSphincs(byte[](\"signature\"), byte[](\"hash\"), byte[](\"key\"), 2));",
            "argument 'msg_hash' expects byte[32], got byte[]",
        ),
        (
            "parameter set",
            "require(OpSphincs(byte[](\"signature\"), OpSigHash(1), byte[](\"key\"), false));",
            "argument 'parameter_set' expects int, got bool",
        ),
        (
            "one-time signature size",
            "require(OpWotsC(byte[](\"signature\"), OpSigHash(1), OpSigHash(1)));",
            "argument 'signature' expects byte[1728], got byte[]",
        ),
    ];

    for (name, statement, expected_error) in invalid {
        let source = format!("contract Test() {{ entry test() {{ {statement} require(true); }} }}");
        let err = compile_contract(&source, &[], CompileOptions::default()).expect_err(&format!("{name} should be rejected"));
        assert!(err.to_string().contains(expected_error), "unexpected error for {name}: {err}");
    }
}
