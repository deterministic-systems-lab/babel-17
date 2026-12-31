//== preamble
ghost function count_matches(xs: seq<int>, x: int): int
  decreases |xs|
{
  if |xs| == 0 then 0 else (if xs[0] == x then 1 else 0) + count_matches(xs[1..], x)
}
//== signature
method majority_element(xs: vec<i64>) returns (result: i64)
  requires forall i: int :: 0 <= i < |xs| ==> xs[i] >= 0
  requires |xs| > 0
  requires exists x: int :: (x in xs && x >= 0) && count_matches(xs, x) > |xs| / 2
  ensures result >= 0
  ensures count_matches(xs, result) > |xs| / 2
//== solution
lemma cm_drop(s: seq<int>, j: int, v: int)
  requires 0 <= j < |s|
  ensures count_matches(s[j..], v) == (if s[j] == v then 1 else 0) + count_matches(s[j + 1..], v)
{
  assert s[j..][0] == s[j];
  assert s[j..][1..] == s[j + 1..];
}

method majority_element(xs: vec<i64>) returns (result: i64)
  requires forall i: int :: 0 <= i < |xs| ==> xs[i] >= 0
  requires |xs| > 0
  requires exists x: int :: (x in xs && x >= 0) && count_matches(xs, x) > |xs| / 2
  ensures result >= 0
  ensures count_matches(xs, result) > |xs| / 2
{
  var n := |xs|;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant forall q :: 0 <= q < i ==> count_matches(xs, xs[q]) <= n / 2
  {
    var v := xs[i];
    var c := 0;
    var j := n;
    while j > 0
      invariant 0 <= j <= n
      invariant c == count_matches(xs[j..], v)
    {
      j := j - 1;
      cm_drop(xs, j, v);
      if xs[j] == v {
        c := c + 1;
      }
    }
    assert xs[0..] == xs;
    if c > n / 2 {
      return v;
    }
    i := i + 1;
  }
  ghost var x :| (x in xs && x >= 0) && count_matches(xs, x) > |xs| / 2;
  ghost var p :| 0 <= p < n && xs[p] == x;
  assert false;
  return 0;
}
