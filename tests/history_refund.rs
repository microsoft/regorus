// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![cfg(all(feature = "rvm", feature = "history"))]

//! `examples/history/refund.rego` over named records.

use regorus::languages::history_table::{HistoryStore, Record, Value as Field};
use regorus::languages::rego::compiler::Compiler;
use regorus::rvm::vm::RegoVM;
use regorus::{Engine, Value};
use std::sync::Arc;

const POLICY: &str = include_str!("../examples/history/refund.rego");

fn authorize(customer: &str, account: &str) -> Record {
    Record::new([
        ("action", Field::str("authorize")),
        ("customer_id", Field::str(customer)),
        ("account_id", Field::str(account)),
    ])
}

fn approve(refund: &str, customer: &str, amount: i64) -> Record {
    Record::new([
        ("action", Field::str("approve")),
        ("refund_id", Field::str(refund)),
        ("customer_id", Field::str(customer)),
        ("approved_amount", Field::int(amount)),
    ])
}

/// Refund `(refund, account, amount)` justified by witness `(customer, approved)`.
fn allow(
    history: &[Record],
    refund: &str,
    account: &str,
    amount: i64,
    customer: &str,
    approved: i64,
) -> bool {
    let mut engine = Engine::new();
    engine
        .add_policy("refund.rego".into(), POLICY.into())
        .unwrap();
    let policy = engine
        .compile_with_entrypoint(&"data.refunds.allow".into())
        .unwrap();
    let program = Compiler::compile_from_policy(&policy, &["data.refunds.allow"]).unwrap();
    let store = Arc::new(HistoryStore::new());
    let handle = store.new_history().unwrap();
    store.append(&handle, history).unwrap();
    let request = Record::new([
        ("action", Field::str("refund")),
        ("refund_id", Field::str(refund)),
        ("account_id", Field::str(account)),
        ("amount", Field::int(amount)),
        ("customer_id", Field::str(customer)),
        ("approved_amount", Field::int(approved)),
    ]);
    let input = serde_json::json!({
        "action": "refund",
        "refund_id": refund,
        "account_id": account,
        "amount": amount,
        "customer_id": customer,
        "approved_amount": approved,
    });
    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.attach_history(store).unwrap();
    vm.set_input(Value::from_json_str(&input.to_string()).unwrap());
    vm.set_history_input(handle, request).unwrap();
    vm.execute_entry_point_by_name("data.refunds.allow")
        .unwrap()
        == Value::Bool(true)
}

#[test]
fn refund_requires_covering_approval_after_authorization() {
    let ok = [authorize("cus", "acc"), approve("r1", "cus", 100)];
    assert!(allow(&ok, "r1", "acc", 100, "cus", 100), "exact cover");
    assert!(allow(&ok, "r1", "acc", 60, "cus", 100), "partial refund");
    assert!(
        !allow(&ok, "r1", "acc", 101, "cus", 100),
        "amount exceeds approval"
    );
    assert!(
        !allow(&ok, "r1", "acc", 101, "cus", 200),
        "forged approved amount"
    );
    assert!(
        !allow(&ok, "r2", "acc", 10, "cus", 100),
        "approval for another refund"
    );
    assert!(
        !allow(&ok, "r1", "other", 10, "cus", 100),
        "account not authorized"
    );
    assert!(!allow(&[], "r1", "acc", 10, "cus", 100), "empty history");
    let swapped = [authorize("acc", "cus"), approve("r1", "cus", 100)];
    assert!(
        !allow(&swapped, "r1", "acc", 10, "cus", 100),
        "customer_id and account_id are distinct fields"
    );
    let shared = [authorize("x", "x"), approve("x", "x", 100)];
    assert!(
        allow(&shared, "x", "x", 10, "x", 100),
        "equal raw ids in distinct fields"
    );
    let late = [approve("r1", "cus", 100), authorize("cus", "acc")];
    assert!(
        !allow(&late, "r1", "acc", 10, "cus", 100),
        "authorized after approval"
    );
    let other = [authorize("eve", "acc"), approve("r1", "cus", 100)];
    assert!(
        !allow(&other, "r1", "acc", 10, "cus", 100),
        "authorized for another customer"
    );
    assert!(
        !allow(&other, "r1", "acc", 10, "eve", 100),
        "forged customer"
    );
    let noise = [
        authorize("cus", "acc"),
        approve("r9", "cus", 5),
        approve("r1", "cus", 50),
        approve("r1", "cus", 100),
    ];
    assert!(
        allow(&noise, "r1", "acc", 80, "cus", 100),
        "witness picks the covering approval"
    );
    assert!(
        !allow(&noise, "r1", "acc", 80, "cus", 50),
        "smaller approval does not cover"
    );
}
