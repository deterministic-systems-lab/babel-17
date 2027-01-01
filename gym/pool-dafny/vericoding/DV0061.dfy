//== preamble
ghost function max_left(s: seq<int>, i: int): int
  requires 0 <= i && i < |s|
  decreases i
{
  if i == 0 then s[0]
  else
    // the port's two calls to max_left(s, i - 1), bound once, so the compiled copy isn't exponential
    var prev := max_left(s, i - 1);
    if prev < s[i] then s[i] else prev
}

ghost function max_right(s: seq<int>, i: int): int
  requires 0 <= i && i < |s|
  decreases |s| - i
{
  if i == |s| - 1 then s[i]
  else
    // the port's two calls to max_right(s, i + 1), bound once, so the compiled copy isn't exponential
    var next := max_right(s, i + 1);
    if next < s[i] then s[i] else next
}

ghost function water_at(s: seq<int>, i: int): int
  requires 0 <= i && i < |s|
{
  (if max_left(s, i) < max_right(s, i) then max_left(s, i) else max_right(s, i)) - s[i]
}

ghost function water(s: seq<int>, k: int): int
  requires 0 <= k && k <= |s|
  decreases k
{
  if k == 0 then 0 else water(s, k - 1) + water_at(s, k - 1)
}
//== signature
method rain(heights: vec<i64>) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |heights|) ==> heights[i] >= 0
  requires forall i: int :: (0 <= i && i < |heights|) ==> in_i64(water(heights, i) + water_at(heights, i))
  ensures result >= 0
  ensures |heights| < 3 ==> result == 0
  ensures result == water(heights, |heights|)
//== solution
method rain(heights: vec<i64>) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |heights|) ==> heights[i] >= 0
  requires forall i: int :: (0 <= i && i < |heights|) ==> in_i64(water(heights, i) + water_at(heights, i))
  ensures result >= 0
  ensures |heights| < 3 ==> result == 0
  ensures result == water(heights, |heights|)
{
  var n := |heights|;
  if n == 0 {
    return 0;
  }
  // rm[k] is max_right(heights, k), filled from the right
  var rm := new int[n];
  rm[n - 1] := heights[n - 1];
  var j := n - 1;
  while j > 0
    invariant 0 <= j < n
    invariant forall k: int :: j <= k < n ==> rm[k] == max_right(heights, k)
  {
    j := j - 1;
    rm[j] := if rm[j + 1] < heights[j] then heights[j] else rm[j + 1];
  }
  var res: int := 0;
  var lmax: int := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant res == water(heights, i)
    invariant res >= 0
    invariant n < 3 ==> res == 0
    invariant i > 0 ==> lmax == max_left(heights, i - 1)
  {
    var h: int := heights[i];
    if i == 0 || lmax < h {
      lmax := h;
    }
    assert lmax == max_left(heights, i);
    var rmax := rm[i];
    assert rmax == max_right(heights, i) && rmax >= h;
    var w := (if lmax < rmax then lmax else rmax) - h;
    assert w == water_at(heights, i);
    assert i == 0 || i == n - 1 ==> w == 0;
    res := res + w;
    i := i + 1;
  }
  assert in_i64(water(heights, n - 1) + water_at(heights, n - 1));
  result := res;
}
