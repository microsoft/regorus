#![cfg(feature = "runtime")]

use history_store::Store;
use history_syntax::{Component, Record, Ty, Value};
use junco_core::{HistoryError, limits::Unmetered, observation::ObservationWorld};

#[test]
fn shared_byte_domains_do_not_share_field_types() {
    let strings = Store::new(2).unwrap();
    let integers = Store::new(2).unwrap();
    let s = Value::str("42");
    let text = strings
        .encode_record(
            &Record::new([("x", s.clone())]),
            &mut Unmetered,
            &mut ObservationWorld,
        )
        .unwrap();
    let number = integers
        .encode_record(
            &Record::new([("x", Value::int(42))]),
            &mut Unmetered,
            &mut ObservationWorld,
        )
        .unwrap();
    let bytes = integers.numeric_store();
    assert_eq!(bytes.validate_event(&text), Ok(()));
    assert_eq!(bytes.validate_event(&number), Ok(()));
    assert_eq!(
        bytes.intern(
            Component(0),
            &s.to_bytes(),
            &mut Unmetered,
            &mut ObservationWorld
        ),
        Ok(text.component(0))
    );
    assert_ne!(text.component(0), number.component(0));
    assert_eq!(text.component(1), 0);
    assert_eq!(strings.fields(), [("x".into(), Some(Ty::Str))]);
    assert_eq!(integers.fields(), [("x".into(), Some(Ty::Int))]);
}

#[test]
fn full_store_reports_the_first_failing_field() {
    let store = Store::new(1).unwrap();
    let encode = |r: Record| store.encode_record(&r, &mut Unmetered, &mut ObservationWorld);
    encode(Record::new([("z", Value::int(1))])).unwrap();
    let two_errors = Record::new([("z", Value::str("s")), ("a", Value::int(1))]);
    assert_eq!(
        encode(two_errors),
        Err(HistoryError::FieldCapacity {
            field: "a".into(),
            capacity: 1
        })
    );
    assert_eq!(
        encode(Record::new([("z", Value::str("s"))])),
        Err(HistoryError::FieldType {
            field: "z".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
    assert_eq!(store.fields(), [("z".into(), Some(Ty::Int))]);
}
