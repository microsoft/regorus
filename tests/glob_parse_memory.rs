// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.
#![cfg(all(feature = "regex", not(feature = "mimalloc")))]

use regorus::{Engine, Value};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Tracking;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Tracking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = System.alloc(layout);
        if !ptr.is_null() {
            let current = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK.fetch_max(current, Ordering::Relaxed);
        }
        ptr
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout);
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
    }
}

#[global_allocator]
static ALLOCATOR: Tracking = Tracking;

#[test]
fn overlong_glob_does_not_copy_entire_input_before_limit() {
    let mut engine = Engine::new();
    engine
        .add_policy(
            "glob.rego".into(),
            "package test\nimport rego.v1\np := regex.globs_match(input, \"a\")".into(),
        )
        .unwrap();
    engine.set_input(Value::from("a".repeat(4 * 1024 * 1024)));
    let baseline = LIVE.load(Ordering::Relaxed);
    PEAK.store(baseline, Ordering::Relaxed);
    let result = engine.eval_rule("data.test.p".into());
    let extra = PEAK.load(Ordering::Relaxed).saturating_sub(baseline);
    assert!(result
        .unwrap_err()
        .to_string()
        .contains("at most 256 tokens"));
    assert!(
        extra < 2 * 1024 * 1024,
        "evaluation allocated {extra} extra bytes"
    );
}
