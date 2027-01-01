//! Check that the `Arbitrary` instances only produce valid lists and vectors.
#![cfg(feature = "arbitrary")]

use crate::{List, ProgressiveList, Value, Vector};
use arbitrary::{Arbitrary, Unstructured};
use proptest::prelude::*;
use std::fmt::Debug;
use tree_hash::{Hash256, TreeHash};
use typenum::{U1, U4, U9, U33, U1099511627776, Unsigned};

fn check_list<T, N>(bytes: &[u8])
where
    T: Value + Send + Sync + Debug + for<'a> Arbitrary<'a>,
    N: Unsigned + Debug,
{
    let list = List::<T, N>::arbitrary(&mut Unstructured::new(bytes)).unwrap();
    assert!(list.len() <= N::to_usize());

    let items = list.to_vec();
    assert_eq!(items.len(), list.len());

    let fresh = List::<T, N>::new(items).unwrap();
    assert_eq!(list, fresh);
    assert_eq!(list.tree_hash_root(), fresh.tree_hash_root());
}

fn check_vector<T, N>(bytes: &[u8])
where
    T: Value + Send + Sync + Debug + for<'a> Arbitrary<'a>,
    N: Unsigned + Debug,
{
    let vector = Vector::<T, N>::arbitrary(&mut Unstructured::new(bytes)).unwrap();
    assert_eq!(vector.len(), N::to_usize());

    let items = vector.to_vec();
    assert_eq!(items.len(), N::to_usize());

    let fresh = Vector::<T, N>::new(items).unwrap();
    assert_eq!(vector, fresh);
    assert_eq!(vector.tree_hash_root(), fresh.tree_hash_root());
}

fn check_progressive_list<T>(bytes: &[u8])
where
    T: Value + Send + Sync + Debug + for<'a> Arbitrary<'a>,
{
    let list = ProgressiveList::<T>::arbitrary(&mut Unstructured::new(bytes)).unwrap();
    let items = list.to_vec();
    assert_eq!(items.len(), list.len());

    let fresh = ProgressiveList::<T>::new(items).unwrap();
    assert_eq!(list.tree_hash_root(), fresh.tree_hash_root());
}

proptest! {
    #[test]
    fn list_u8(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
        check_list::<u8, U9>(&bytes);
        check_list::<u8, U33>(&bytes);
    }

    #[test]
    fn list_u64(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
        check_list::<u64, U1>(&bytes);
        check_list::<u64, U9>(&bytes);
    }

    #[test]
    fn list_hash256(bytes in proptest::collection::vec(any::<u8>(), 0..512)) {
        check_list::<Hash256, U4>(&bytes);
    }

    #[test]
    fn list_huge_limit(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
        check_list::<u64, U1099511627776>(&bytes);
    }

    #[test]
    fn vector_u8(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
        check_vector::<u8, U9>(&bytes);
        check_vector::<u8, U33>(&bytes);
    }

    #[test]
    fn vector_u64(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
        check_vector::<u64, U1>(&bytes);
        check_vector::<u64, U9>(&bytes);
    }

    #[test]
    fn vector_hash256(bytes in proptest::collection::vec(any::<u8>(), 0..512)) {
        check_vector::<Hash256, U4>(&bytes);
    }

    #[test]
    fn progressive_list_u64(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
        check_progressive_list::<u64>(&bytes);
    }

    #[test]
    fn progressive_list_hash256(bytes in proptest::collection::vec(any::<u8>(), 0..512)) {
        check_progressive_list::<Hash256>(&bytes);
    }
}
