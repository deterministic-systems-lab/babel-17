//== preamble
ghost function count_rec(a: seq<int>, x: int): int
  decreases |a|
{
  if |a| == 0 then 0 else count_rec(a[1..], x) + (if a[0] == x then 1 else 0)
}

ghost function singles(s: seq<int>, a: seq<int>): seq<int>
  decreases |s|
{
  if |s| == 0
  then []
  else if count_rec(a, s[|s| - 1]) == 1
  then singles(s[..|s| - 1], a) + [s[|s| - 1]]
  else singles(s[..|s| - 1], a)
}
//== signature
method remove_duplicates(a: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: (0 <= i && i < |a|) ==> count_rec(a, a[i]) >= 1
  ensures forall i: int :: (0 <= i && i < |result|) ==> count_rec(a, result[i]) == 1
  ensures forall i: int :: (0 <= i && i < |a|) ==> ((a[i] in result) == (count_rec(a, a[i]) == 1))
  ensures result == singles(a, a)
//== solution
// the port's second spec, count_of, and its def
method count_of(a: vec<i64>, x: i64) returns (c: i64)
  ensures c == count_rec(a, x)
{
  c := 0;
  var k := |a|;
  while k > 0
    invariant 0 <= k <= |a|
    invariant 0 <= c <= |a| - k
    invariant c == count_rec(a[k..], x)
    decreases k
  {
    assert a[k - 1..][1..] == a[k..];
    if a[k - 1] == x {
      c := c + 1;
    }
    k := k - 1;
  }
  assert a[0..] == a;
}

lemma singles_contains(s: seq<int>, a: seq<int>, x: int)
  ensures (x in singles(s, a)) == (x in s && count_rec(a, x) == 1)
  decreases |s|
{
  if |s| > 0 {
    singles_contains(s[..|s| - 1], a, x);
    assert s == s[..|s| - 1] + [s[|s| - 1]];
  }
}

method remove_duplicates(a: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: (0 <= i && i < |a|) ==> count_rec(a, a[i]) >= 1
  ensures forall i: int :: (0 <= i && i < |result|) ==> count_rec(a, result[i]) == 1
  ensures forall i: int :: (0 <= i && i < |a|) ==> ((a[i] in result) == (count_rec(a, a[i]) == 1))
  ensures result == singles(a, a)
{
  var r: vec<i64> := [];
  var i := 0;
  while i < |a|
    invariant 0 <= i <= |a|
    invariant |r| <= i
    invariant r == singles(a[..i], a)
    decreases |a| - i
  {
    var x := a[i];
    var c := count_of(a, x);
    assert a[..i + 1][..i] == a[..i];
    if c == 1 {
      r := r + [x];
    }
    i := i + 1;
  }
  assert a[..i] == a;
  forall y: int
    ensures (y in singles(a, a)) == (y in a && count_rec(a, y) == 1)
  {
    singles_contains(a, a, y);
  }
  result := r;
}
