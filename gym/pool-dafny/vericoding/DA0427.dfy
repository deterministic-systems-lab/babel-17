//== preamble
ghost predicate valid_output(n: int, result: seq<int>)
{
  ((|result| == n && (forall i: int :: (0 <= i && i < n) ==> result[i] >= 0))
   && (forall i: int :: (0 <= i && i < n - 1) ==> result[i] <= result[i + 1]))
  && (forall i: int :: (0 <= i && i < n - 1) ==> result[i + 1] - result[i] <= 1)
}

ghost predicate is_stable(result: seq<int>)
{
  forall i: int :: (0 <= i && i < |result| - 1) ==> !(result[i] + 2 <= result[i + 1])
}

ghost function sum_seq(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum_seq(s[1..])
}
//== signature
method solve(n: i64, heights: vec<i64>) returns (result: vec<i64>)
  requires n > 0
  requires |heights| == n
  requires forall i: int :: (0 <= i && i < n) ==> heights[i] >= 0
  requires forall i: int :: (0 <= i && i < n - 1) ==> heights[i] < heights[i + 1]
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(sum_seq(heights[i..]))
  ensures valid_output(n, result)
  ensures sum_seq(result) == sum_seq(heights)
  ensures is_stable(result)
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result| - 1) ==> (result[i] != result[i + 1] || result[j] != result[j + 1])
//== solution
ghost function tri(m: int): int
  decreases m
{
  if m <= 0 then 0 else tri(m - 1) + (m - 1)
}

lemma tri_bound(m: int)
  requires m >= 0
  ensures tri(m) >= 0
  ensures m >= 1 ==> tri(m) >= m - 1
  decreases m
{
  if m > 0 {
    tri_bound(m - 1);
  }
}

lemma ge_index(h: seq<int>, i: int)
  requires 0 <= i < |h|
  requires forall k: int :: 0 <= k < |h| ==> h[k] >= 0
  requires forall k: int :: 0 <= k < |h| - 1 ==> h[k] < h[k + 1]
  ensures h[i] >= i
  decreases i
{
  if i > 0 {
    ge_index(h, i - 1);
  }
}

lemma sum_snoc(a: seq<int>, x: int)
  ensures sum_seq(a + [x]) == sum_seq(a) + x
  decreases |a|
{
  if |a| == 0 {
    assert a + [x] == [x];
  } else {
    assert (a + [x])[1..] == a[1..] + [x];
    sum_snoc(a[1..], x);
  }
}

// s split by n, as the reference splits it
lemma split(s: int, n: int)
  requires s >= 0 && n >= 1
  ensures s == n * (s / n) + s % n
  ensures 0 <= s % n < n && s / n >= 0
  ensures n * (s / n) >= s / n
{
  var b := s / n;
  assert n * b == b + (n - 1) * b;
  assert (n - 1) * b >= 0;
}

lemma mul_step(j: int, b: int)
  ensures (j + 1) * b == j * b + b
{
}

// the heights' total less tri(n) = 0 + 1 + ... + (n - 1), at least 0 since heights[i] >= i
method excess(n: int, heights: seq<int>) returns (s: int)
  requires n > 0 && |heights| == n
  requires forall i: int :: (0 <= i && i < n) ==> heights[i] >= 0
  requires forall i: int :: (0 <= i && i < n - 1) ==> heights[i] < heights[i + 1]
  ensures s >= 0
  ensures s + tri(n) == sum_seq(heights)
{
  s := 0;
  var i: int := n;
  ghost var q: int := 0;
  while i > 0
    invariant 0 <= i <= n
    invariant 0 <= s && 0 <= q
    invariant q + tri(i) == tri(n)
    invariant s + q == sum_seq(heights[i..])
    decreases i
  {
    ge_index(heights, i - 1);
    assert heights[i - 1..][1..] == heights[i..];
    s := s + (heights[i - 1] - (i - 1));
    q := q + (i - 1);
    i := i - 1;
  }
  assert heights[0..] == heights;
}

lemma shape(out: seq<int>, n: int, b: int, r: int)
  requires |out| == n && b >= 0 && 0 <= r < n
  requires forall k: int :: 0 <= k < n ==> out[k] == b + k + (if k < r then 1 else 0)
  ensures valid_output(n, out)
  ensures is_stable(out)
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |out| - 1) ==> (out[i] != out[i + 1] || out[j] != out[j + 1])
{
  forall i: int, j: int | ((0 <= i && i < j) && j < |out| - 1)
    ensures out[i] != out[i + 1] || out[j] != out[j + 1]
  {
    assert out[i] == out[i + 1] ==> i + 1 == r;
    assert out[j] == out[j + 1] ==> j + 1 == r;
  }
}

method solve(n: i64, heights: vec<i64>) returns (result: vec<i64>)
  requires n > 0
  requires |heights| == n
  requires forall i: int :: (0 <= i && i < n) ==> heights[i] >= 0
  requires forall i: int :: (0 <= i && i < n - 1) ==> heights[i] < heights[i + 1]
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(sum_seq(heights[i..]))
  ensures valid_output(n, result)
  ensures sum_seq(result) == sum_seq(heights)
  ensures is_stable(result)
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result| - 1) ==> (result[i] != result[i + 1] || result[j] != result[j + 1])
{
  var s := excess(n, heights);
  assert heights[0..] == heights;
  assert in_i64(sum_seq(heights[0..]));
  tri_bound(n);
  split(s, n);
  var b := s / n;
  var r := s % n;
  // the final heights are b, b + 1, ..., b + n - 1, with 1 more on each of the first r
  var out: seq<i64> := [];
  ghost var ts: int := 0;
  var j: int := 0;
  while j < n
    invariant 0 <= j <= n
    invariant |out| == j
    invariant forall k: int :: 0 <= k < j ==> out[k] == b + k + (if k < r then 1 else 0)
    invariant sum_seq(out) == ts
    invariant ts == j * b + tri(j) + (if j < r then j else r)
    decreases n - j
  {
    var v := b + j + (if j < r then 1 else 0);
    assert 0 <= v <= s + tri(n);
    sum_snoc(out, v);
    mul_step(j, b);
    assert tri(j + 1) == tri(j) + j;
    out := out + [v];
    ts := ts + v;
    j := j + 1;
  }
  shape(out, n, b, r);
  result := out;
}
