//== preamble
ghost function count_overtaken_helper(current_points: seq<int>, awards: seq<int>, d: int, pos: int, used_awards: int): int
  requires |current_points| == |awards|
  requires d >= 1 && d <= |current_points|
  requires d - 1 < |current_points|
  requires forall i: int :: 0 <= i && i < |awards| - 1 ==> awards[i] >= awards[i + 1]
  requires 0 <= pos && pos <= d - 1
  requires 0 <= used_awards && used_awards <= |awards|
  decreases (d - 1) - pos
{
  if pos >= d - 1 then 0
  else if ((|awards| - used_awards > 0 && used_awards < |awards|)
           && current_points[pos] + awards[(|awards| - 1) - used_awards] <= current_points[d - 1] + awards[0])
  then 1 + count_overtaken_helper(current_points, awards, d, pos + 1, used_awards + 1)
  else count_overtaken_helper(current_points, awards, d, pos + 1, used_awards)
}

ghost function count_overtaken(current_points: seq<int>, awards: seq<int>, d: int): int
  requires |current_points| == |awards|
  requires d >= 1 && d <= |current_points|
  requires d - 1 < |current_points|
  requires forall i: int :: 0 <= i && i < |awards| - 1 ==> awards[i] >= awards[i + 1]
{
  count_overtaken_helper(current_points, awards, d, 0, 0)
}
//== signature
method solve(current_points: vec<i64>, awards: vec<i64>, n: i64, d: i64) returns (result: i64)
  requires forall i: int :: 0 <= i && i < |current_points| - 1 ==> current_points[i] >= current_points[i + 1]
  requires forall i: int :: 0 <= i && i < |awards| - 1 ==> awards[i] >= awards[i + 1]
  requires |current_points| == n
  requires |awards| == n
  requires n >= 1
  requires n <= 200000
  requires d >= 1
  requires d <= n
  requires d - 1 < |current_points|
  requires forall i: int, j: int :: (0 <= i && i < n) && (0 <= j && j < n) ==> in_i64(current_points[i] + awards[j])
  ensures 1 <= result
  ensures result <= d
  ensures result == d - count_overtaken(current_points, awards, d)
//== solution
method solve(current_points: vec<i64>, awards: vec<i64>, n: i64, d: i64) returns (result: i64)
  requires forall i: int :: 0 <= i && i < |current_points| - 1 ==> current_points[i] >= current_points[i + 1]
  requires forall i: int :: 0 <= i && i < |awards| - 1 ==> awards[i] >= awards[i + 1]
  requires |current_points| == n
  requires |awards| == n
  requires n >= 1
  requires n <= 200000
  requires d >= 1
  requires d <= n
  requires d - 1 < |current_points|
  requires forall i: int, j: int :: (0 <= i && i < n) && (0 <= j && j < n) ==> in_i64(current_points[i] + awards[j])
  ensures 1 <= result
  ensures result <= d
  ensures result == d - count_overtaken(current_points, awards, d)
{
  var target := current_points[d - 1] + awards[0];
  var used := 0;
  var pos := 0;
  while pos < d - 1
    invariant 0 <= pos <= d - 1
    invariant 0 <= used <= pos
    invariant used + count_overtaken_helper(current_points, awards, d, pos, used) == count_overtaken(current_points, awards, d)
    decreases d - 1 - pos
  {
    if (n - used > 0 && used < n) && current_points[pos] + awards[(n - 1) - used] <= target {
      used := used + 1;
    }
    pos := pos + 1;
  }
  assert count_overtaken_helper(current_points, awards, d, pos, used) == 0;
  result := d - used;
}
