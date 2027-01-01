//== preamble
//== signature
method maximum(s: vec<i64>, k: i64) returns (result: vec<i64>)
  requires 1 <= k && k <= |s|
  requires 1 <= |s| && |s| <= 1000
  requires forall x: int :: x in s ==> (-1000 <= x && x <= 1000)
  ensures |result| == k
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < k) ==> result[i] <= result[j]
  ensures forall x: int :: x in result ==> x in s
  ensures forall x: int :: x in result ==> multiset(result)[x] <= multiset(s)[x]
  ensures forall x: int :: (x in s && x > result[0]) ==> multiset(result)[x] == multiset(s)[x]
//== solution
// insertion sort by adjacent swaps
method sort_all(a: vec<i64>) returns (r: vec<i64>)
  ensures |r| == |a|
  ensures sorted(r)
  ensures multiset(r) == multiset(a)
{
  var v: seq<i64> := a;
  var i := 0;
  while i < |v|
    invariant 0 <= i <= |v|
    invariant |v| == |a|
    invariant forall p: int, q: int :: 0 <= p < q < i ==> v[p] <= v[q]
    invariant multiset(v) == multiset(a)
    decreases |v| - i
  {
    var j := i;
    while j > 0 && v[j - 1] > v[j]
      invariant 0 <= j <= i
      invariant |v| == |a|
      invariant multiset(v) == multiset(a)
      invariant forall p: int, q: int :: 0 <= p < q <= i && q != j ==> v[p] <= v[q]
      invariant forall q: int :: j < q <= i ==> v[j] <= v[q]
      decreases j
    {
      var tmp := v[j - 1];
      v := v[j - 1 := v[j]][j := tmp];
      j := j - 1;
    }
    i := i + 1;
  }
  r := v;
}

method maximum(s: vec<i64>, k: i64) returns (result: vec<i64>)
  requires 1 <= k && k <= |s|
  requires 1 <= |s| && |s| <= 1000
  requires forall x: int :: x in s ==> (-1000 <= x && x <= 1000)
  ensures |result| == k
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < k) ==> result[i] <= result[j]
  ensures forall x: int :: x in result ==> x in s
  ensures forall x: int :: x in result ==> multiset(result)[x] <= multiset(s)[x]
  ensures forall x: int :: (x in s && x > result[0]) ==> multiset(result)[x] == multiset(s)[x]
{
  // s sorted, then its last k elements; those before them are at most result[0]
  var v := sort_all(s);
  var off := |v| - k;
  result := v[off..];
  assert v == v[..off] + result;
  assert multiset(v) == multiset(v[..off]) + multiset(result);
  forall x: int | x in result
    ensures x in s
  {
    assert x in multiset(s);
  }
  forall x: int | x in s && x > result[0]
    ensures multiset(result)[x] == multiset(s)[x]
  {
    assert x !in v[..off];
  }
}
