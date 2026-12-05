use crate::{List, ProgressiveList, Vector};
use ssz_derive::{Decode, Encode};
use tree_hash::{FieldShape, MerkleShape, TreeHash};
use tree_hash_derive::TreeHash;
use typenum::{U0, U1, U2, U3, U4, U8, U1099511627776};

#[derive(Debug, Clone, PartialEq, Encode, Decode, TreeHash)]
struct Pair {
    a: u32,
    b: u32,
}

const UINT8: MerkleShape = MerkleShape::uint(8);
const UINT16: MerkleShape = MerkleShape::uint(16);
const UINT32: MerkleShape = MerkleShape::uint(32);
const UINT64: MerkleShape = MerkleShape::uint(64);
const PAIR: MerkleShape =
    MerkleShape::container(&[FieldShape::new("a", &UINT32), FieldShape::new("b", &UINT32)]);

#[test]
fn list_is_a_list_of_the_element_shape_and_limit() {
    // Oracle: SSZ merkleizes `List[type, N]` over the chunks of `N` elements, then mixes in the length.
    // The tree is `ceil(log2(N))` levels deep less the packing depth, and the root mixes in the length.
    const VECTOR: MerkleShape = MerkleShape::vector(&UINT64, 3);

    // Basic elements: a byte list of capacity 4, and an empty limit, which is legal for a list.
    assert_eq!(*List::<u8, U4>::MERKLE_SHAPE, MerkleShape::list(&UINT8, 4));
    assert_eq!(*List::<u8, U0>::MERKLE_SHAPE, MerkleShape::list(&UINT8, 0));

    // The validator registry limit, 2^40, reaches the shape without truncation.
    assert_eq!(
        *List::<u64, U1099511627776>::MERKLE_SHAPE,
        MerkleShape::list(&UINT64, 1 << 40)
    );

    // Composite elements: a list of vectors, and a list of containers with fields `a` and `b`.
    assert_eq!(
        *List::<Vector<u64, U3>, U2>::MERKLE_SHAPE,
        MerkleShape::list(&VECTOR, 2)
    );
    assert_eq!(*List::<Pair, U8>::MERKLE_SHAPE, MerkleShape::list(&PAIR, 8));
}

#[test]
fn vector_is_a_vector_of_the_element_shape_and_length() {
    // Oracle: SSZ merkleizes `Vector[type, N]` over the chunks of its `N` elements.
    // The root is the tree root alone, with no length mixed in.
    const LIST: MerkleShape = MerkleShape::list(&UINT8, 2);

    // Basic elements: four `uint64`, and one byte, the shortest legal vector.
    assert_eq!(
        *Vector::<u64, U4>::MERKLE_SHAPE,
        MerkleShape::vector(&UINT64, 4)
    );
    assert_eq!(
        *Vector::<u8, U1>::MERKLE_SHAPE,
        MerkleShape::vector(&UINT8, 1)
    );

    // Composite elements: a vector of lists, and a vector of containers with fields `a` and `b`.
    assert_eq!(
        *Vector::<List<u8, U2>, U3>::MERKLE_SHAPE,
        MerkleShape::vector(&LIST, 3)
    );
    assert_eq!(
        *Vector::<Pair, U8>::MERKLE_SHAPE,
        MerkleShape::vector(&PAIR, 8)
    );
}

#[test]
fn empty_vector_is_opaque() {
    // SSZ forbids `Vector[type, 0]`, so an empty vector declares no shape, as an empty byte array does.
    assert_eq!(*Vector::<u64, U0>::MERKLE_SHAPE, MerkleShape::opaque());
    assert_eq!(*Vector::<u8, U0>::MERKLE_SHAPE, *<[u8; 0]>::MERKLE_SHAPE);
}

#[test]
fn progressive_list_is_a_progressive_list_of_the_element_shape() {
    // Oracle: EIP-7916 merkleizes `ProgressiveList[type]` progressively, then mixes in the length.
    const LIST: MerkleShape = MerkleShape::list(&UINT8, 4);

    assert_eq!(
        *ProgressiveList::<u16>::MERKLE_SHAPE,
        MerkleShape::progressive_list(&UINT16)
    );

    // Composite elements: a progressive list of byte lists of capacity 4.
    assert_eq!(
        *ProgressiveList::<List<u8, U4>>::MERKLE_SHAPE,
        MerkleShape::progressive_list(&LIST)
    );
}
