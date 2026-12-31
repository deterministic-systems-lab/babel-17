//== preamble
datatype node = node(is_end: bool, children: vec<option<node>>)

ghost predicate is_empty(n: node)
  requires |n.children| == 256
{
  !n.is_end && (forall i: int :: 0 <= i < 256 ==> n.children[i].none?)
}

ghost predicate well_formed(n: node)
  decreases n
{
  |n.children| == 256
  && (forall i: int :: 0 <= i < 256 ==>
        match n.children[i]
        case none => true
        case some(c) => well_formed(c) && (|c.children| == 256 && !is_empty(c)))
}

ghost predicate has_key(n: node, key: seq<int>)
  decreases |key|
{
  if |key| == 0 then n.is_end
  else if 0 <= key[0] && key[0] < |n.children| then
    (match n.children[key[0]]
     case none => false
     case some(c) => has_key(c, key[1..]))
  else false
}

ghost function view(n: node): iset<seq<int>>
{
  iset key: seq<int> | has_key(n, key)
}

ghost function opt_view(o: option<node>): iset<seq<int>>
{
  match o
  case none => iset{}
  case some(n) => view(n)
}

ghost predicate opt_well_formed(o: option<node>)
{
  match o
  case none => true
  case some(n) => well_formed(n) && !is_empty(n)
}
//== signature
method search(tree: option<node>, key: vec<i64>) returns (res: bool)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> 0 <= k && k < 256
  ensures res == (key in opt_view(tree))
//== solution
method search_at(n: node, key: vec<i64>, i: int) returns (res: bool)
  requires forall k: int :: k in key ==> 0 <= k && k < 256
  requires 0 <= i <= |key|
  ensures res == has_key(n, key[i..])
  decreases |key| - i
{
  if i == |key| {
    assert |key[i..]| == 0;
    return n.is_end;
  }
  var c := key[i];
  assert c in key;
  assert key[i..][0] == c;
  assert key[i..][1..] == key[i + 1..];
  if c < |n.children| {
    match n.children[c]
    case none =>
      return false;
    case some(ch) =>
      res := search_at(ch, key, i + 1);
  } else {
    return false;
  }
}

method search(tree: option<node>, key: vec<i64>) returns (res: bool)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> 0 <= k && k < 256
  ensures res == (key in opt_view(tree))
{
  match tree
  case none =>
    return false;
  case some(n) =>
    assert key[0..] == key;
    res := search_at(n, key, 0);
}
