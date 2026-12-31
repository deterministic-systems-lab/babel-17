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
method delete(tree: option<node>, key: vec<i64>) returns (res: option<node>)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  ensures opt_well_formed(res)
  ensures opt_view(res) == opt_view(tree) - {key}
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

lemma drop_eq(y: seq<int>, k: seq<int>, i: int)
  requires 0 <= i < |k|
  ensures (y == k[i..]) == (|y| > 0 && y[0] == k[i] && y[1..] == k[i + 1..])
{
  if |y| > 0 && y[0] == k[i] && y[1..] == k[i + 1..] {
    assert y == [y[0]] + y[1..];
    assert k[i..] == [k[i]] + k[i + 1..];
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

lemma wf_node(v: i64, e: bool, l: option<node>, m: option<node>, r: option<node>)
  requires 0 <= v < 256
  requires opt_well_formed(l)
  requires opt_well_formed(m)
  requires opt_well_formed(r)
  requires forall s: seq<int> :: s in opt_view(l) ==> |s| > 0 && s[0] < v
  requires forall s: seq<int> :: s in opt_view(r) ==> |s| > 0 && s[0] > v
  ensures well_formed(node(v, e, l, m, r))
{
}

method prune(v: i64, e: bool, l: option<node>, m: option<node>, r: option<node>) returns (res: option<node>)
  ensures res == if !e && l.none? && m.none? && r.none? then none else some(node(v, e, l, m, r))
{
  if !e && l.none? && m.none? && r.none? {
    res := none;
  } else {
    res := some(node(v, e, l, m, r));
  }
}

method delete_at(tree: option<node>, key: vec<i64>, i: i64) returns (res: option<node>)
  requires opt_well_formed(tree)
  requires 0 <= i < |key|
  ensures opt_well_formed(res)
  ensures forall y: seq<int> :: hk(res, y) == (hk(tree, y) && y != key[i..])
  decreases tree
{
  match tree
  case none =>
    res := none;
  case some(n) =>
    var v, e, l, m, r := n.val, n.is_end, n.left, n.mid, n.right;
    var c := key[i];
    forall y: seq<int> {
      drop_eq(y, key, i);
    }
    if c < v {
      forall s: seq<int> {
        view_hk(l, s);
      }
      assert forall s: seq<int> :: s in opt_view(l) ==> |s| > 0 && s[0] < v;
      var l2 := delete_at(l, key, i);
      forall s: seq<int> {
        view_hk(l2, s);
      }
      assert forall s: seq<int> :: s in opt_view(l2) ==> |s| > 0 && s[0] < v;
      wf_node(v, e, l2, m, r);
      res := prune(v, e, l2, m, r);
    } else if c > v {
      forall s: seq<int> {
        view_hk(r, s);
      }
      assert forall s: seq<int> :: s in opt_view(r) ==> |s| > 0 && s[0] > v;
      var r2 := delete_at(r, key, i);
      forall s: seq<int> {
        view_hk(r2, s);
      }
      assert forall s: seq<int> :: s in opt_view(r2) ==> |s| > 0 && s[0] > v;
      wf_node(v, e, l, m, r2);
      res := prune(v, e, l, m, r2);
    } else if i + 1 == |key| {
      assert |key[i + 1..]| == 0;
      res := prune(v, false, l, m, r);
    } else {
      var m2 := delete_at(m, key, i + 1);
      res := prune(v, e, l, m2, r);
    }
}

method delete(tree: option<node>, key: vec<i64>) returns (res: option<node>)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  ensures opt_well_formed(res)
  ensures opt_view(res) == opt_view(tree) - {key}
{
  forall y: seq<int> {
    view_hk(tree, y);
  }
  if |key| == 0 {
    return tree;
  }
  assert key[0..] == key;
  res := delete_at(tree, key, 0);
  forall y: seq<int> {
    view_hk(res, y);
  }
}
