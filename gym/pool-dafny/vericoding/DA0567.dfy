//== preamble
ghost predicate is_sorted(a: seq<int>)
{
  forall i: int :: (0 <= i && i < |a| - 1) ==> a[i] <= a[i + 1]
}

ghost predicate can_sort_by_allowed(a: seq<int>, allowed_pos: seq<bool>)
  requires |allowed_pos| == |a|
{
  forall j: int, i: int, k: int :: (((0 <= j && j <= i) && (i < k && k < |a|)) && !allowed_pos[i]) ==> a[j] <= a[k]
}
//== signature
method can_sort(a: vec<i64>, allowed_pos: vec<bool>) returns (result: bool, r: vec<i64>)
  requires |a| > 1
  requires |allowed_pos| == |a|
  ensures |r| == |a|
  ensures multiset(r) == multiset(a)
  ensures result == is_sorted(r)
  ensures result == can_sort_by_allowed(a, allowed_pos)
//== solution
// the port's second spec, sort_all, and its def: insertion sort by adjacent swaps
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

lemma sorted_pair(s: seq<int>, j: int, k: int)
  requires is_sorted(s)
  requires 0 <= j <= k < |s|
  ensures s[j] <= s[k]
  decreases k - j
{
  if j < k {
    sorted_pair(s, j + 1, k);
  }
}

lemma unsorted(s: seq<int>, j: int, k: int)
  requires 0 <= j < k < |s|
  requires s[j] > s[k]
  ensures !is_sorted(s)
{
  if is_sorted(s) {
    sorted_pair(s, j, k);
  }
}

method can_sort(a: vec<i64>, allowed_pos: vec<bool>) returns (result: bool, r: vec<i64>)
  requires |a| > 1
  requires |allowed_pos| == |a|
  ensures |r| == |a|
  ensures multiset(r) == multiset(a)
  ensures result == is_sorted(r)
  ensures result == can_sort_by_allowed(a, allowed_pos)
{
  // mx is the most of a[..i + 1], at a[jm]; at each position i whose swap isn't allowed, every
  // element after i must be at least mx
  var n := |a|;
  var mx := a[0];
  ghost var jm := 0;
  var i := 0;
  while i < n - 1
    invariant 0 <= i <= n - 1
    invariant 0 <= jm <= i && a[jm] == mx
    invariant forall j: int :: 0 <= j <= i ==> a[j] <= mx
    invariant forall j: int, i1: int, k: int :: 0 <= j <= i1 < k < n && i1 < i && !allowed_pos[i1] ==> a[j] <= a[k]
    decreases n - 1 - i
  {
    if !allowed_pos[i] {
      var k := i + 1;
      while k < n
        invariant i + 1 <= k <= n
        invariant forall k3: int :: i < k3 < k ==> mx <= a[k3]
        decreases n - k
      {
        if a[k] < mx {
          unsorted(a, jm, k);
          assert !(a[jm] <= a[k]);
          return false, a;
        }
        k := k + 1;
      }
    }
    i := i + 1;
    if a[i] > mx {
      mx := a[i];
      jm := i;
    }
  }
  var v := sort_all(a);
  assert forall t: int :: 0 <= t < |v| - 1 ==> v[t] <= v[t + 1];
  return true, v;
}
