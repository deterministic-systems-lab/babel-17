//== preamble
datatype node = node(val: i64, low: i64, high: i64, left: option<node>, right: option<node>)

ghost function view(n: node): map<int, int>
  decreases n
{
  if n.left.none? && n.right.none?
  then map[n.low as int := n.val as int]
  else (match n.left case none => map[] case some(l) => view(l))
       + (match n.right case none => map[] case some(r) => view(r))
}

ghost predicate is_segment_tree(n: node)
  decreases n
{
  (((0 <= n.low && n.low < n.high) && 0 <= n.val)
   && ((match n.left
        case none => (match n.right
                      case none => n.high == n.low + 1
                      case some(extra) => false)
        case some(l) => (match n.right
                         case none => false
                         case some(r) =>
                           (((l.low == n.low && l.high == (n.low + n.high) / 2)
                             && (r.low == (n.low + n.high) / 2 && r.high == n.high))
                            && ((is_segment_tree(l) && is_segment_tree(r))
                                && n.val == (if l.val > r.val then l.val else r.val)))))
       && ((forall k: int :: (k in view(n)) == (n.low <= k && k < n.high))
           && (forall k: int :: k in view(n) ==> view(n)[k] <= n.val))))
}
//== signature
method build(l: i64, r: i64) returns (res: node)
  requires 0 <= l && l < r
  requires r - l <= 16000
  ensures is_segment_tree(res)
  ensures res.low == l
  ensures res.high == r
  ensures forall k: int :: l <= k && k < r ==> k in view(res) && view(res)[k] == 0
//== solution
method build_range(l: i64, r: i64) returns (res: node)
  requires 0 <= l && l < r
  requires r - l <= 16000
  ensures is_segment_tree(res)
  ensures res.low == l
  ensures res.high == r
  ensures forall k: int :: l <= k && k < r ==> k in view(res) && view(res)[k] == 0
  decreases r - l
{
  if l + 1 == r {
    res := node(0, l, r, none, none);
    assert view(res) == map[l as int := 0];
  } else {
    var mid: i64 := (l + r) / 2;
    var a := build_range(l, mid);
    var b := build_range(mid, r);
    var top := if a.val > b.val then a.val else b.val;
    res := node(top, l, r, some(a), some(b));
    assert view(res) == view(a) + view(b);
    forall k: int
      ensures (k in view(res)) == (l <= k && k < r)
    {
      assert (k in view(a)) == (l <= k && k < mid);
      assert (k in view(b)) == (mid <= k && k < r);
    }
    forall k: int | k in view(res)
      ensures view(res)[k] <= top
    {
      if k in view(b) {
        assert view(b)[k] <= b.val;
      } else {
        assert view(a)[k] <= a.val;
      }
    }
    forall k: int | l <= k && k < r
      ensures k in view(res) && view(res)[k] == 0
    {
      if k < mid {
        assert (k in view(b)) == (mid <= k && k < r);
        assert k !in view(b);
      }
    }
  }
}

method build(l: i64, r: i64) returns (res: node)
  requires 0 <= l && l < r
  requires r - l <= 16000
  ensures is_segment_tree(res)
  ensures res.low == l
  ensures res.high == r
  ensures forall k: int :: l <= k && k < r ==> k in view(res) && view(res)[k] == 0
{
  res := build_range(l, r);
}
