//== preamble
ghost function greedy_pack_from_end_helper(a: seq<int>, pos: int, boxes_left: int, capacity: int, current_box_space: int): int
  requires capacity >= 1
  requires forall i: int :: 0 <= i < |a| ==> 1 <= a[i] && a[i] <= capacity
  requires boxes_left >= 1
  requires 0 <= current_box_space && current_box_space <= capacity
  decreases pos + 1
{
  if pos < 0 then 0
  else if pos >= |a| then 0
  else if a[pos] > capacity then 0
  else if a[pos] <= current_box_space then
    1 + greedy_pack_from_end_helper(a, pos - 1, boxes_left, capacity, current_box_space - a[pos])
  else if boxes_left > 1 then
    1 + greedy_pack_from_end_helper(a, pos - 1, boxes_left - 1, capacity, capacity - a[pos])
  else 0
}

ghost function greedy_pack_from_end(a: seq<int>, boxes: int, capacity: int): int
  requires boxes >= 1
  requires capacity >= 1
  requires forall i: int :: 0 <= i < |a| ==> 1 <= a[i] && a[i] <= capacity
{
  greedy_pack_from_end_helper(a, |a| - 1, boxes, capacity, capacity)
}
//== signature
method solve(m: i64, k: i64, a: vec<i64>, n: i64) returns (result: i64)
  requires m >= 1
  requires k >= 1
  requires forall i: int :: 0 <= i < |a| ==> 1 <= a[i] && a[i] <= k
  requires |a| == n
  requires n >= 0
  ensures 0 <= result
  ensures result <= n
  ensures result == greedy_pack_from_end(a, m, k)
//== solution
method solve(m: i64, k: i64, a: vec<i64>, n: i64) returns (result: i64)
  requires m >= 1
  requires k >= 1
  requires forall i: int :: 0 <= i < |a| ==> 1 <= a[i] && a[i] <= k
  requires |a| == n
  requires n >= 0
  ensures 0 <= result
  ensures result <= n
  ensures result == greedy_pack_from_end(a, m, k)
{
  var pos: int := n - 1;
  var boxes: int := m;
  var space: int := k;
  var count: int := 0;
  while pos >= 0
    invariant -1 <= pos < n
    invariant boxes >= 1
    invariant 0 <= space <= k
    invariant count == n - 1 - pos
    invariant count + greedy_pack_from_end_helper(a, pos, boxes, k, space) == greedy_pack_from_end(a, m, k)
    decreases pos + 1
  {
    var x := a[pos];
    if x <= space {
      space := space - x;
    } else if boxes > 1 {
      boxes := boxes - 1;
      space := k - x;
    } else {
      return count;
    }
    count := count + 1;
    pos := pos - 1;
  }
  return count;
}
