//== preamble
ghost function spec_sum(s: seq<int>, start: int, end: int): int
  requires (0 <= start && start <= end) && end <= |s|
  decreases end - start
{
  if start >= end then 0 else s[end - 1] + spec_sum(s, start, end - 1)
}
//== signature
method max_subarray_sum(s: vec<i64>) returns (result: i64)
  requires |s| > 0
  requires |s| <= 100000
  requires forall i: int, j: int :: (0 <= i && i <= j) && j < |s| ==> in_i64(spec_sum(s, i, j) + s[j])
  ensures forall i: int, j: int :: (0 <= i && i <= j) && j <= |s| ==> spec_sum(s, i, j) <= result
  ensures exists i: int, j: int :: ((0 <= i && i <= j) && j <= |s|) && spec_sum(s, i, j) == result
//== solution
method max_subarray_sum(s: vec<i64>) returns (result: i64)
  requires |s| > 0
  requires |s| <= 100000
  requires forall i: int, j: int :: (0 <= i && i <= j) && j < |s| ==> in_i64(spec_sum(s, i, j) + s[j])
  ensures forall i: int, j: int :: (0 <= i && i <= j) && j <= |s| ==> spec_sum(s, i, j) <= result
  ensures exists i: int, j: int :: ((0 <= i && i <= j) && j <= |s|) && spec_sum(s, i, j) == result
{
  var best, bi, bj, cur, cs, k := 0, 0, 0, 0, 0, 0;
  while k < |s|
    invariant 0 <= k <= |s|
    invariant 0 <= cs <= k && 0 <= cur && spec_sum(s, cs, k) == cur
    invariant forall i: int :: 0 <= i <= k ==> spec_sum(s, i, k) <= cur
    invariant 0 <= bi <= bj <= k && spec_sum(s, bi, bj) == best && 0 <= best
    invariant forall i: int, j: int :: 0 <= i <= j <= k ==> spec_sum(s, i, j) <= best
  {
    var next := cur + s[k];
    if next < 0 {
      cur, cs := 0, k + 1;
    } else {
      cur := next;
    }
    if best < cur {
      best, bi, bj := cur, cs, k + 1;
    }
    k := k + 1;
  }
  if bi < bj {
    assert in_i64(spec_sum(s, bi, bj - 1) + s[bj - 1]);
  }
  result := best;
}
