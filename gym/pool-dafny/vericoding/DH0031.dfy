//== preamble
//== signature
method sort_third(a: vec<i64>) returns (sorted_even: vec<i64>)
  requires |a| > 0
  ensures |sorted_even| == |a|
  ensures forall i: int, j: int :: (((0 <= i && i < j) && j < |sorted_even|) && (i % 3 == 0 && j % 3 == 0)) ==> sorted_even[i] <= sorted_even[j]
  ensures forall i: int :: ((0 <= i && i < |a|) && i % 3 != 0) ==> sorted_even[i] == a[i]
  ensures multiset(a) == multiset(sorted_even)
//== solution
// the port's ghost-fn div3, which only its def uses
ghost predicate div3(k: int)
{
  k % 3 == 0
}

method sort_third(a: vec<i64>) returns (sorted_even: vec<i64>)
  requires |a| > 0
  ensures |sorted_even| == |a|
  ensures forall i: int, j: int :: (((0 <= i && i < j) && j < |sorted_even|) && (i % 3 == 0 && j % 3 == 0)) ==> sorted_even[i] <= sorted_even[j]
  ensures forall i: int :: ((0 <= i && i < |a|) && i % 3 != 0) ==> sorted_even[i] == a[i]
  ensures multiset(a) == multiset(sorted_even)
{
  // exchange sort over the positions divisible by three: after step i, position i holds the least
  // such element from i on
  var n := |a|;
  var v := a;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |v| == n
    invariant multiset(a) == multiset(v)
    invariant forall k: int :: 0 <= k < n && !div3(k) ==> v[k] == a[k]
    invariant forall x: int, y: int :: 0 <= x < i <= y < n && div3(x) && div3(y) ==> v[x] <= v[y]
    invariant forall x: int, y: int :: 0 <= x < y < i && div3(x) && div3(y) ==> v[x] <= v[y]
    decreases n - i
  {
    var j := i + 1;
    while j < n
      invariant i < j <= n
      invariant |v| == n
      invariant multiset(a) == multiset(v)
      invariant forall k: int :: 0 <= k < n && !div3(k) ==> v[k] == a[k]
      invariant forall x: int, y: int :: 0 <= x < i <= y < n && div3(x) && div3(y) ==> v[x] <= v[y]
      invariant forall x: int, y: int :: 0 <= x < y < i && div3(x) && div3(y) ==> v[x] <= v[y]
      invariant forall y: int :: i < y < j && div3(i) && div3(y) ==> v[i] <= v[y]
      decreases n - j
    {
      if i % 3 == 0 && j % 3 == 0 && v[i] > v[j] {
        var tmp := v[i];
        v := v[i := v[j]][j := tmp];
      }
      j := j + 1;
    }
    i := i + 1;
  }
  sorted_even := v;
}
