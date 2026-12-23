pub fn packs_original_compiler_stream_after_all_roots_pass() {
    use chrono_harness::route_evidence::pack_cargo_roots;
    use serde_json::{Value, json};
    use std::fs;

    let directory = tempfile::tempdir().unwrap();
    let cwd = fs::canonicalize(directory.path()).unwrap();
    let stream = b"compiler original\n";
    let receipt = cwd.join("receipt.json");
    let records = cwd.join("roots.jsonl");
    fs::write(cwd.join("stdout"), stream).unwrap();
    let process = json!({"cwd":cwd,"stdout":{"path":"stdout","size":stream.len(),"sha256":chrono_harness::sha256(stream)}});
    let original = serde_json::to_vec(&json!({"process":process})).unwrap();
    fs::write(&receipt, &original).unwrap();
    let reference =
        json!({"path":receipt,"length":original.len(),"sha256":chrono_harness::sha256(&original)});
    let write_rows = |rows: &[(&str, &Value)]| {
        let lines: Vec<_> = rows
            .iter()
            .map(|(path, id)| json!({"receipt":id,"target":{"source":cwd.join(path)}}).to_string())
            .collect();
        fs::write(&records, lines.join("\n") + "\n").unwrap();
    };
    let invoke = |names: &[&str]| {
        let selection: Vec<_> = names.iter().map(|s| (*s).to_owned()).collect();
        let mut bytes = Vec::new();
        let status = pack_cargo_roots(&records, &selection, &mut bytes);
        if status.is_err() {
            assert!(
                bytes.is_empty(),
                "failed collections must not publish an archive"
            );
        }
        status.map(|_| bytes)
    };
    write_rows(&[("tests.rs", &reference), ("main.rs", &reference)]);
    let bytes = invoke(&["main.rs", "tests.rs"]).unwrap();
    assert_eq!(bytes.last(), Some(&b'\n'));
    let archive: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(archive["receipt"]["process"], process);
    assert_eq!(
        archive["roots"],
        json!([
            {"path":"main.rs","original":{"target":{"source":cwd.join("main.rs")}}},
            {"path":"tests.rs","original":{"target":{"source":cwd.join("tests.rs")}}}
        ])
    );
    assert_eq!(
        archive["cargo_stdout_zlib_hex"],
        json!({
            "hex":"78da4bcecf2dc8cc492d52c82fca4ccfcc4bcce10200446d06db",
            "length":26,"sha256":"43df840943555d65778b9672d3319323e06c6747af0036ba6ac0291203c6e681"
        })
    );
    // The stream itself is addressed by bytes. Preserve collector field order
    // and the compact ASCII JSON encoding for Unicode checkout paths.
    let unicode_source = serde_json::to_string(&cwd.join("té🫒.rs")).unwrap();
    fs::write(
        &records,
        format!(
            r#"{{"target":{{"source":{unicode_source}}},"receipt":{reference},"dep_info":{{}}}}"#
        ),
    )
    .unwrap();
    let wire = String::from_utf8(invoke(&["té🫒.rs"]).unwrap()).unwrap();
    assert!(wire.contains(r#""path":"t\u00e9\ud83e\uded2.rs","original":{"target":{"source":"#));
    assert!(wire.contains(r#"t\u00e9\ud83e\uded2.rs"},"dep_info":{}"#));
    write_rows(&[("tests.rs", &reference), ("main.rs", &reference)]);

    let selection_error = "Cargo proof root selection differs from its registration";
    assert_eq!(invoke(&["main.rs"]).unwrap_err(), selection_error);
    assert_eq!(
        invoke(&["main.rs", "absent.rs"]).unwrap_err(),
        selection_error
    );
    assert_eq!(
        invoke(&["main.rs", "main.rs"]).unwrap_err(),
        selection_error
    );
    write_rows(&[("main.rs", &reference), ("main.rs", &reference)]);
    assert_eq!(
        invoke(&["main.rs"]).unwrap_err(),
        "duplicate collected Cargo source root"
    );
    let mut other = reference.clone();
    other["length"] = json!(0);
    write_rows(&[("main.rs", &reference), ("tests.rs", &other)]);
    assert_eq!(
        invoke(&["main.rs", "tests.rs"]).unwrap_err(),
        "Cargo proof roots were collected from different builds"
    );
    write_rows(&[("main.rs", &reference)]);
    // Even with a valid digest in the surviving metadata, neither missing
    // original can be replaced by an empty stream or a partial archive.
    for path in [cwd.join("stdout"), receipt.clone()] {
        let absent = cwd.join("withheld");
        fs::rename(&path, &absent).unwrap();
        let error = invoke(&["main.rs"]).unwrap_err();
        assert!(error.starts_with(&format!("{}: ", path.display())));
        fs::rename(absent, &path).unwrap();
    }
    fs::write(cwd.join("stdout"), b"Compiler original\n").unwrap();
    assert_eq!(
        invoke(&["main.rs"]).unwrap_err(),
        "Cargo compiler stdout changed after collection"
    );
    fs::write(cwd.join("stdout"), b"changed").unwrap();
    assert_eq!(
        invoke(&["main.rs"]).unwrap_err(),
        "Cargo compiler stdout changed after collection"
    );
    fs::write(receipt, b"{}").unwrap();
    assert_eq!(
        invoke(&["main.rs"]).unwrap_err(),
        "Cargo build receipt changed after collection"
    );
}
