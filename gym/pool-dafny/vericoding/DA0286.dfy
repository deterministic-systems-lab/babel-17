//== preamble
ghost function max_diff_helper(s: seq<int>, index: int, current_max: int): int
  requires 1 <= index
  requires index <= |s|
  requires current_max >= 0
  decreases |s| - index
{
  if index >= |s|
  then current_max
  else max_diff_helper(s, index + 1, if s[index] - s[index - 1] > current_max then s[index] - s[index - 1] else current_max)
}

ghost function max_diff(s: seq<int>): int
  requires |s| >= 2
{
  if |s| <= 1
  then 0
  else max_diff_helper(s, 2, if s[1] - s[0] >= 0 then s[1] - s[0] else 0)
}
//== signature
method solve(holds: vec<i64>) returns (result: i64)
  requires |holds| >= 3
  requires forall i: int :: 0 <= i && i < |holds| - 1 ==> holds[i] < holds[i + 1]
  requires forall i: int :: 0 <= i && i < |holds| - 2 ==> in_i64(holds[i + 2] - holds[i])
  ensures result >= 0
  ensures exists k: int :: (1 <= k && k < |holds| - 1) && result == max_diff(holds[..k] + holds[k + 1..])
  ensures forall k: int :: 1 <= k && k < |holds| - 1 ==> result <= max_diff(holds[..k] + holds[k + 1..])
//== solution
lemma step_fits(h: seq<int>, k: int, i: int)
  requires forall x: int :: 0 <= x && x < |h| - 1 ==> h[x] < h[x + 1]
  requires forall x: int :: 0 <= x && x < |h| - 2 ==> in_i64(h[x + 2] - h[x])
  requires 1 <= k < |h| - 1 && 1 <= i < |h| - 1
  ensures (if i < k then h[i] else h[i + 1]) - (if i - 1 < k then h[i - 1] else h[i]) > 0
  ensures in_i64((if i < k then h[i] else h[i + 1]) - (if i - 1 < k then h[i - 1] else h[i]))
{
  assert h[i - 1] < h[i];
  assert h[i] < h[i + 1];
  assert in_i64(h[(i - 1) + 2] - h[i - 1]);
}

method diff_without(holds: vec<i64>, k: int) returns (d: i64)
  requires |holds| >= 3
  requires forall i: int :: 0 <= i && i < |holds| - 1 ==> holds[i] < holds[i + 1]
  requires forall i: int :: 0 <= i && i < |holds| - 2 ==> in_i64(holds[i + 2] - holds[i])
  requires 1 <= k < |holds| - 1
  ensures d == max_diff(holds[..k] + holds[k + 1..])
  ensures d >= 0
{
  var n := |holds|;
  ghost var s := holds[..k] + holds[k + 1..];
  assert |s| == n - 1;
  assert forall j: int :: 0 <= j < n - 1 ==> s[j] == (if j < k then holds[j] else holds[j + 1]);
  var a0 := holds[0];
  var a1 := if 1 < k then holds[1] else holds[2];
  step_fits(holds, k, 1);
  var cur: i64 := a1 - a0;
  var i := 2;
  while i < n - 1
    invariant 2 <= i <= n - 1
    invariant cur >= 0
    invariant max_diff_helper(s, i, cur) == max_diff(s)
  {
    var a := if i < k then holds[i] else holds[i + 1];
    var b := if i - 1 < k then holds[i - 1] else holds[i];
    step_fits(holds, k, i);
    assert a == s[i] && b == s[i - 1];
    var dd: i64 := a - b;
    if dd > cur {
      cur := dd;
    }
    i := i + 1;
  }
  d := cur;
}

method solve(holds: vec<i64>) returns (result: i64)
  requires |holds| >= 3
  requires forall i: int :: 0 <= i && i < |holds| - 1 ==> holds[i] < holds[i + 1]
  requires forall i: int :: 0 <= i && i < |holds| - 2 ==> in_i64(holds[i + 2] - holds[i])
  ensures result >= 0
  ensures exists k: int :: (1 <= k && k < |holds| - 1) && result == max_diff(holds[..k] + holds[k + 1..])
  ensures forall k: int :: 1 <= k && k < |holds| - 1 ==> result <= max_diff(holds[..k] + holds[k + 1..])
{
  var n := |holds|;
  var best := diff_without(holds, 1);
  ghost var bk := 1;
  var k := 2;
  while k < n - 1
    invariant 2 <= k <= n - 1
    invariant 1 <= bk < n - 1
    invariant best >= 0
    invariant best == max_diff(holds[..bk] + holds[bk + 1..])
    invariant forall j: int :: 1 <= j < k ==> best <= max_diff(holds[..j] + holds[j + 1..])
  {
    var d := diff_without(holds, k);
    if d < best {
      best := d;
      bk := k;
    }
    k := k + 1;
  }
  result := best;
}
