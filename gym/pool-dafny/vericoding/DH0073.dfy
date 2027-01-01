//== preamble
ghost predicate is_palindrome(s: seq<int>)
{
  forall i: int :: (0 <= i && i < |s|) ==> s[i] == s[|s| - 1 - i]
}

ghost function sum_elements(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum_elements(s[1..])
}
//== signature
method will_it_fly(q: vec<i64>, w: i64) returns (result: bool)
  requires forall i: int :: (0 <= i && i < |q|) ==> in_i64(q[i] + sum_elements(q[i + 1..]))
  ensures result == (is_palindrome(q) && sum_elements(q) <= w)
//== solution
method will_it_fly(q: vec<i64>, w: i64) returns (result: bool)
  requires forall i: int :: (0 <= i && i < |q|) ==> in_i64(q[i] + sum_elements(q[i + 1..]))
  ensures result == (is_palindrome(q) && sum_elements(q) <= w)
{
  var n := |q|;
  var pal := true;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant pal == (forall k: int :: 0 <= k < i ==> q[k] == q[n - 1 - k])
  {
    if q[i] != q[n - 1 - i] {
      pal := false;
    }
    i := i + 1;
  }
  var acc: int := 0;
  var j := n;
  while j > 0
    invariant 0 <= j <= n
    invariant acc == sum_elements(q[j..])
  {
    j := j - 1;
    assert q[j..][1..] == q[j + 1..];
    acc := q[j] + acc;
  }
  assert q[0..] == q;
  result := pal && acc <= w;
}
