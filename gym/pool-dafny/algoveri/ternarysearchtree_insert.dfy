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
method insert(tree: option<node>, key: vec<i64>) returns (res: node)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  requires |key| > 0
  ensures well_formed(res)
  ensures !is_empty(res)
  ensures view(res) == opt_view(tree) + {key}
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

lemma vw(n: node, k: seq<int>)
  ensures (k in view(n)) == hk(some(n), k)
{
  view_hk(some(n), k);
}

method chain(key: vec<i64>, i: i64) returns (res: node)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  requires 0 <= i < |key|
  ensures well_formed(res)
  ensures !is_empty(res)
  ensures forall y: seq<int> :: hk(some(res), y) == (y == key[i..])
  decreases |key| - i
{
  assert key[i] in key;
  forall y: seq<int> {
    drop_eq(y, key, i);
  }
  if i + 1 == |key| {
    assert |key[i + 1..]| == 0;
    res := node(key[i], true, none, none, none);
  } else {
    var c := chain(key, i + 1);
    res := node(key[i], false, none, some(c), none);
  }
}

method insert_at(tree: option<node>, key: vec<i64>, i: i64) returns (res: node)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  requires 0 <= i < |key|
  ensures well_formed(res)
  ensures !is_empty(res)
  ensures forall y: seq<int> :: hk(some(res), y) == (hk(tree, y) || y == key[i..])
  decreases tree
{
  match tree
  case none =>
    res := chain(key, i);
  case some(n) =>
    var c := key[i];
    assert c in key;
    forall y: seq<int> {
      drop_eq(y, key, i);
    }
    if c < n.val {
      forall s: seq<int> {
        view_hk(n.left, s);
      }
      var l2 := insert_at(n.left, key, i);
      forall s: seq<int> {
        vw(l2, s);
      }
      res := node(n.val, n.is_end, some(l2), n.mid, n.right);
    } else if c > n.val {
      forall s: seq<int> {
        view_hk(n.right, s);
      }
      var r2 := insert_at(n.right, key, i);
      forall s: seq<int> {
        vw(r2, s);
      }
      res := node(n.val, n.is_end, n.left, n.mid, some(r2));
    } else if i + 1 == |key| {
      assert |key[i + 1..]| == 0;
      res := node(n.val, true, n.left, n.mid, n.right);
    } else {
      var m2 := insert_at(n.mid, key, i + 1);
      res := node(n.val, n.is_end, n.left, some(m2), n.right);
    }
}

method insert(tree: option<node>, key: vec<i64>) returns (res: node)
  requires opt_well_formed(tree)
  requires forall k: int :: k in key ==> (0 <= k && k < 256)
  requires |key| > 0
  ensures well_formed(res)
  ensures !is_empty(res)
  ensures view(res) == opt_view(tree) + {key}
{
  forall y: seq<int> {
    view_hk(tree, y);
  }
  assert key[0..] == key;
  res := insert_at(tree, key, 0);
  forall y: seq<int> {
    vw(res, y);
  }
}
