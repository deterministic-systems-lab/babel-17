//== preamble
datatype node = node(val: i64, is_end: bool, left: option<node>, mid: option<node>, right: option<node>)

ghost predicate is_empty(n: node)
{
  !n.is_end && (n.left.none? && (n.mid.none? && n.right.none?))
}

ghost function keys(o: option<node>, p: seq<int>, lo: int, hi: int): set<seq<int>>
  decreases o
{
  match o
  case none => {}
  case some(n) =>
    (keys(n.left, p, lo, if n.val < hi then n.val as int else hi)
     + keys(n.right, p, if n.val > lo then n.val as int else lo, hi))
    + (if lo < n.val && n.val < hi
       then keys(n.mid, p + [n.val as int], -9223372036854775809, 9223372036854775808)
            + (if n.is_end then {p + [n.val as int]} else {})
       else {})
}

ghost function view(n: node): set<seq<int>>
{
  keys(some(n), [], -9223372036854775809, 9223372036854775808)
}

ghost predicate well_formed(n: node)
  decreases n
{
  (0 <= n.val && n.val < 256)
  && ((match n.left
       case none => true
       case some(l) => (well_formed(l) && !is_empty(l))
                       && (forall s: seq<int> :: s in view(l) ==> (|s| > 0 && s[0] < n.val)))
      && ((match n.right
           case none => true
           case some(r) => (well_formed(r) && !is_empty(r))
                           && (forall s: seq<int> :: s in view(r) ==> (|s| > 0 && s[0] > n.val)))
          && (match n.mid
              case none => true
              case some(m) => well_formed(m) && !is_empty(m))))
}

ghost function opt_view(o: option<node>): set<seq<int>>
{
  match o
  case none => {}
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
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  ensures res == (key in opt_view(tree))
//== solution
ghost predicate hk(o: option<node>, k: seq<int>)
  decreases o
{
  match o
  case none => false
  case some(n) =>
    if |k| == 0 then false
    else if k[0] < n.val then hk(n.left, k)
    else if k[0] > n.val then hk(n.right, k)
    else if |k| == 1 then n.is_end
    else hk(n.mid, k[1..])
}

lemma hk_range(o: option<node>, k: seq<int>)
  requires hk(o, k)
  ensures |k| > 0 && -9223372036854775809 < k[0] < 9223372036854775808
  decreases o
{
  match o
  case some(n) =>
    if k[0] < n.val {
      hk_range(n.left, k);
    } else if k[0] > n.val {
      hk_range(n.right, k);
    }
}

lemma keys_hk(o: option<node>, p: seq<int>, lo: int, hi: int, y: seq<int>)
  ensures (y in keys(o, p, lo, hi))
          == (|y| > |p| && y[..|p|] == p && lo < y[|p|] < hi && hk(o, y[|p|..]))
  decreases o
{
  match o
  case none =>
  case some(n) =>
    var v := n.val as int;
    keys_hk(n.left, p, lo, if v < hi then v else hi, y);
    keys_hk(n.right, p, if v > lo then v else lo, hi, y);
    keys_hk(n.mid, p + [v], -9223372036854775809, 9223372036854775808, y);
    if |y| > |p| {
      var k := y[|p|..];
      assert k[0] == y[|p|];
      assert (y == p + [v]) == (|y| == |p| + 1 && y[..|p|] == p && y[|p|] == v);
      if |y| > |p| + 1 {
        assert k[1..] == y[|p| + 1..];
        assert (y[..|p| + 1] == p + [v]) == (y[..|p|] == p && y[|p|] == v);
        if hk(n.mid, y[|p| + 1..]) {
          hk_range(n.mid, y[|p| + 1..]);
        }
      }
    }
}

lemma view_hk(o: option<node>, k: seq<int>)
  ensures (k in opt_view(o)) == hk(o, k)
{
  match o
  case none =>
  case some(n) =>
    keys_hk(o, [], -9223372036854775809, 9223372036854775808, k);
    if |k| > 0 {
      assert k[0..] == k;
      assert k[..0] == [];
    }
    if hk(o, k) {
      hk_range(o, k);
    }
}

method search_at(tree: option<node>, key: vec<i64>, i: i64) returns (res: bool)
  requires 0 <= i <= |key|
  ensures res == hk(tree, key[i..])
  decreases tree
{
  match tree
  case none => return false;
  case some(n) =>
    if i == |key| {
      return false;
    }
    var c := key[i];
    assert key[i..][0] == c;
    if c < n.val {
      res := search_at(n.left, key, i);
    } else if c > n.val {
      res := search_at(n.right, key, i);
    } else if i + 1 == |key| {
      res := n.is_end;
    } else {
      assert key[i..][1..] == key[i + 1..];
      res := search_at(n.mid, key, i + 1);
    }
}

method search(tree: option<node>, key: vec<i64>) returns (res: bool)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  ensures res == (key in opt_view(tree))
{
  view_hk(tree, key);
  assert key[0..] == key;
  res := search_at(tree, key, 0);
}
