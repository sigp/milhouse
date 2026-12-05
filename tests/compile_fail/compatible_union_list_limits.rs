//! Two containers that hold byte lists of capacities 4 and 5 in one field have incompatible Merkleization.
use milhouse::List;
use tree_hash_derive::TreeHash;
use typenum::{U4, U5};

#[derive(TreeHash)]
struct Short {
    payload: List<u8, U4>,
}

#[derive(TreeHash)]
struct Long {
    payload: List<u8, U5>,
}

#[derive(TreeHash)]
#[tree_hash(enum_behaviour = "compatible_union")]
enum Payload {
    #[tree_hash(selector = "1")]
    Short(Short),
    #[tree_hash(selector = "2")]
    Long(Long),
}

fn main() {}
