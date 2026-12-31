//== preamble
ghost function max(a: int, b: int): int
{
  if a > b then a else b
}

ghost function lcs_spec(s1: seq<int>, s2: seq<int>): int
  decreases |s1| + |s2|
{
  if |s1| == 0 || |s2| == 0 then 0
  else if s1[|s1| - 1] == s2[|s2| - 1] then 1 + lcs_spec(s1[..|s1| - 1], s2[..|s2| - 1])
  else max(lcs_spec(s1[..|s1| - 1], s2), lcs_spec(s1, s2[..|s2| - 1]))
}
//== signature
method solve_longest_common_subsequence(s: vec<i64>, t: vec<i64>) returns (length: i64)
  requires |s| <= 3000
  requires |t| <= 3000
  ensures length == lcs_spec(s, t)
  ensures length >= 0
//== solution
lemma lcs_step(a: seq<int>, b: seq<int>, i: int, j: int)
  requires 0 <= i < |a|
  requires 1 <= j <= |b|
  ensures lcs_spec(a[..i + 1], b[..j])
    == if a[i] == b[j - 1] then 1 + lcs_spec(a[..i], b[..j - 1])
       else max(lcs_spec(a[..i], b[..j]), lcs_spec(a[..i + 1], b[..j - 1]))
{
  assert a[..i + 1][..i] == a[..i];
  assert b[..j][..j - 1] == b[..j - 1];
}

method solve_longest_common_subsequence(s: vec<i64>, t: vec<i64>) returns (length: i64)
  requires |s| <= 3000
  requires |t| <= 3000
  ensures length == lcs_spec(s, t)
  ensures length >= 0
{
  var m, n := |s|, |t|;
  var prev: seq<int> := seq(n + 1, k => 0);
  var i := 0;
  while i < m
    invariant 0 <= i <= m
    invariant |prev| == n + 1
    invariant forall k :: 0 <= k <= n ==> prev[k] == lcs_spec(s[..i], t[..k]) && 0 <= prev[k] <= i
  {
    assert lcs_spec(s[..i + 1], t[..0]) == 0;
    var cur: seq<int> := [0];
    var j := 1;
    while j <= n
      invariant 1 <= j <= n + 1
      invariant |cur| == j
      invariant forall k :: 0 <= k < j ==> cur[k] == lcs_spec(s[..i + 1], t[..k]) && 0 <= cur[k] <= i + 1
    {
      lcs_step(s, t, i, j);
      if s[i] == t[j - 1] {
        cur := cur + [prev[j - 1] + 1];
      } else if prev[j] > cur[j - 1] {
        cur := cur + [prev[j]];
      } else {
        cur := cur + [cur[j - 1]];
      }
      j := j + 1;
    }
    prev := cur;
    i := i + 1;
  }
  assert s[..m] == s;
  assert t[..n] == t;
  length := prev[n];
}
