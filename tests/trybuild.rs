//! Compile tests of the shapes that the list types declare.
//!
//! Each file in `tests/compile_fail/` is a compatible union that the derive must refuse.
//! Its `.stderr` file pins the diagnostic, so a refusal for another reason fails the test.
//!
//! To regenerate the `.stderr` files after an intentional diagnostic change, run:
//!
//! ```text
//! TRYBUILD=overwrite cargo test --test trybuild
//! ```

#[test]
#[cfg_attr(miri, ignore = "trybuild runs cargo, which Miri cannot interpret")]
fn compile_fail() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/compile_fail/*.rs");
}
