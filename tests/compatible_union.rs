use milhouse::List;
use tree_hash::{Compatibility, Hash256, TreeHash};
use tree_hash_derive::TreeHash;
use typenum::U4;

#[derive(TreeHash)]
struct Request {
    payload: List<u8, U4>,
}

#[derive(TreeHash)]
struct Response {
    payload: List<u8, U4>,
}

// EIP-8016 refuses a union of options with incompatible Merkleization, and the derive checks it at compile time.
// The two options are distinct containers whose one field `payload` is a byte list of capacity 4.
// Both reduce to one shape only when the list declares its shape, so this file compiles only then.
#[derive(TreeHash)]
#[tree_hash(enum_behaviour = "compatible_union")]
enum Message {
    #[tree_hash(selector = "1")]
    Request(Request),
    #[tree_hash(selector = "2")]
    Response(Response),
}

#[test]
fn union_of_containers_holding_one_list_type_is_compatible() {
    // The two option shapes compare as compatible, not merely as unknown.
    assert_eq!(
        Request::MERKLE_SHAPE.compatibility(Response::MERKLE_SHAPE),
        Compatibility::Compatible
    );

    // Fixture state: the bytes 1, 2 and 3, in the `Request` option under selector 1, then in `Response` under selector 2.
    // Oracle: the roots of the same union and values in the ssz-specs reference (ethereum/ssz-specs 8bdebc4):
    //
    //     uv run python -c 'from ssz import *; L = type("L", (List[Uint8],), {"LIMIT": 4}); Req = type("Request", (Container,), {"__annotations__": {"payload": L}}); Resp = type("Response", (Container,), {"__annotations__": {"payload": L}}); M = type("Message", (CompatibleUnion,), {"OPTIONS": {1: Req, 2: Resp}}); p = L(data=[Uint8(1), Uint8(2), Uint8(3)]); print(M(selector=Uint8(1), data=Req(payload=p)).hash_tree_root().hex(), M(selector=Uint8(2), data=Resp(payload=p)).hash_tree_root().hex())'
    const REQUEST_ROOT: &str = "90a0aada6406bba277498e6c76dafff9ad448e11e725d394172a9376b33863ec";
    const RESPONSE_ROOT: &str = "06fd3661bee370d555ca53eb23524659ec051f8f6252f3bfbb316635862c8a5c";
    let payload = || List::<u8, U4>::new(vec![1, 2, 3]).unwrap();
    let request = Message::Request(Request { payload: payload() });
    let response = Message::Response(Response { payload: payload() });
    assert_eq!(
        request.tree_hash_root(),
        REQUEST_ROOT.parse::<Hash256>().unwrap()
    );
    assert_eq!(
        response.tree_hash_root(),
        RESPONSE_ROOT.parse::<Hash256>().unwrap()
    );
}
