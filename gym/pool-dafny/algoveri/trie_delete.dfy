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
method delete(tree: option<node>, key: vec<i64>) returns (res: option<node>)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> 0 <= k && k < 256
  ensures opt_well_formed(res)
  ensures opt_view(res) == opt_view(tree) - iset{key}
//== solution
lemma empty_no_key(m: node, y: seq<int>)
  requires |m.children| == 256
  requires is_empty(m)
  ensures !has_key(m, y)
{
}

lemma has_key_step(n: node, y: seq<int>)
  requires |y| > 0
  requires 0 <= y[0] < |n.children|
  ensures has_key(n, y) == (y[1..] in opt_view(n.children[y[0]]))
{
}

method all_none(kids: seq<option<node>>) returns (r: bool)
  ensures r == (forall j: int :: 0 <= j < |kids| ==> kids[j].none?)
{
  var j := 0;
  while j < |kids|
    invariant 0 <= j <= |kids|
    invariant forall t: int :: 0 <= t < j ==> kids[t].none?
  {
    if kids[j].some? {
      return false;
    }
    j := j + 1;
  }
  return true;
}

method prune(m: node) returns (res: option<node>)
  requires |m.children| == 256
  ensures is_empty(m) ==> res.none?
  ensures !is_empty(m) ==> res == some(m)
{
  var b := all_none(m.children);
  if !m.is_end && b {
    res := none;
  } else {
    res := some(m);
  }
}

method delete_at(o: option<node>, key: vec<i64>, i: int) returns (res: option<node>)
  requires opt_well_formed(o)
  requires forall k: int :: k in key ==> 0 <= k && k < 256
  requires 0 <= i <= |key|
  ensures opt_well_formed(res)
  ensures opt_view(res) == opt_view(o) - iset{key[i..]}
  decreases |key| - i
{
  match o
  case none =>
    return none;
  case some(n) =>
    var m: node;
    if i == |key| {
      m := node(false, n.children);
      assert well_formed(m);
      forall y: seq<int>
        ensures has_key(m, y) == (has_key(n, y) && y != key[i..])
      {
        assert |key[i..]| == 0;
      }
    } else {
      var c := key[i];
      assert c in key;
      var sub := delete_at(n.children[c], key, i + 1);
      m := node(n.is_end, n.children[c := sub]);
      assert well_formed(m);
      forall y: seq<int>
        ensures has_key(m, y) == (has_key(n, y) && y != key[i..])
      {
        assert key[i..][0] == c;
        assert key[i..][1..] == key[i + 1..];
        if |y| > 0 && 0 <= y[0] < 256 {
          has_key_step(m, y);
          has_key_step(n, y);
          if y[0] == c {
            assert y[1..] in opt_view(sub) <==> y[1..] in opt_view(n.children[c]) && y[1..] != key[i + 1..];
            assert y == key[i..] <==> y[1..] == key[i + 1..];
          }
        }
      }
    }
    forall y: seq<int> | is_empty(m)
      ensures !has_key(m, y)
    {
      empty_no_key(m, y);
    }
    res := prune(m);
    assert opt_view(res) == view(m);
}

method delete(tree: option<node>, key: vec<i64>) returns (res: option<node>)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> 0 <= k && k < 256
  ensures opt_well_formed(res)
  ensures opt_view(res) == opt_view(tree) - iset{key}
{
  assert key[0..] == key;
  res := delete_at(tree, key, 0);
}
