//== preamble
//== signature
method strange_sort_list_helper(s: vec<i64>) returns (sorted_seq: vec<i64>, strange: vec<i64>)
  ensures multiset(s) == multiset(sorted_seq)
  ensures |s| == |sorted_seq|
  ensures |sorted_seq| == |strange|
  ensures sorted(sorted_seq)
  ensures forall i: int :: ((0 <= i && i < |s|) && i % 2 == 0) ==> strange[i] == sorted_seq[i / 2]
  ensures forall i: int :: ((0 <= i && i < |s|) && i % 2 != 0) ==> strange[i] == sorted_seq[|s| - (i - 1) / 2 - 1]
//== solution
lemma insert_keeps_sorted(v: seq<int>, k: int, x: int, w: seq<int>)
  requires sorted(v)
  requires 0 <= k <= |v|
  requires forall m: int :: 0 <= m < k ==> v[m] <= x
  requires k < |v| ==> x < v[k]
  requires w == v[..k] + [x] + v[k..]
  ensures sorted(w)
{
  assert forall m: int :: 0 <= m < k ==> w[m] == v[m];
  assert w[k] == x;
  assert forall m: int :: k < m < |w| ==> w[m] == v[m - 1];
  forall a: int, b: int | 0 <= a < b < |w|
    ensures w[a] <= w[b]
  {
    if b > k {
      assert x < v[k] <= v[b - 1];
      if a > k {
        assert v[a - 1] <= v[b - 1];
      }
    }
  }
}

lemma insert_multiset(v: seq<int>, k: int, x: int, w: seq<int>)
  requires 0 <= k <= |v|
  requires w == v[..k] + [x] + v[k..]
  ensures multiset(w) == multiset(v) + multiset{x}
{
  assert v == v[..k] + v[k..];
}

method insert_sorted(v: seq<i64>, x: i64) returns (w: seq<i64>)
  requires sorted(v)
  ensures |w| == |v| + 1
  ensures multiset(w) == multiset(v) + multiset{x}
  ensures sorted(w)
{
  var k := 0;
  while k < |v| && v[k] <= x
    invariant 0 <= k <= |v|
    invariant forall m: int :: 0 <= m < k ==> v[m] <= x
  {
    k := k + 1;
  }
  w := v[..k] + [x] + v[k..];
  insert_keeps_sorted(v, k, x, w);
  insert_multiset(v, k, x, w);
}

method sort(s: seq<i64>) returns (v: seq<i64>)
  ensures |v| == |s|
  ensures multiset(v) == multiset(s)
  ensures sorted(v)
{
  v := [];
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    invariant |v| == i
    invariant multiset(v) == multiset(s[..i])
    invariant sorted(v)
  {
    assert s[..i + 1] == s[..i] + [s[i]];
    v := insert_sorted(v, s[i]);
    i := i + 1;
  }
  assert s[..i] == s;
}

// strange order: position 2m holds v[m], position 2m + 1 holds v[n - 1 - m]
method zigzag(v: seq<i64>) returns (r: seq<i64>)
  ensures |r| == |v|
  ensures forall j: int :: 0 <= j < |v| && j % 2 == 0 ==> r[j] == v[j / 2]
  ensures forall j: int :: 0 <= j < |v| && j % 2 != 0 ==> r[j] == v[|v| - (j - 1) / 2 - 1]
{
  var n := |v|;
  r := [];
  var t := 0;
  while t < n
    invariant 0 <= t <= n
    invariant |r| == t
    invariant forall j: int :: 0 <= j < t && j % 2 == 0 ==> r[j] == v[j / 2]
    invariant forall j: int :: 0 <= j < t && j % 2 != 0 ==> r[j] == v[n - (j - 1) / 2 - 1]
  {
    if t % 2 == 0 {
      r := r + [v[t / 2]];
    } else {
      r := r + [v[n - (t - 1) / 2 - 1]];
    }
    t := t + 1;
  }
}

method strange_sort_list_helper(s: vec<i64>) returns (sorted_seq: vec<i64>, strange: vec<i64>)
  ensures multiset(s) == multiset(sorted_seq)
  ensures |s| == |sorted_seq|
  ensures |sorted_seq| == |strange|
  ensures sorted(sorted_seq)
  ensures forall i: int :: ((0 <= i && i < |s|) && i % 2 == 0) ==> strange[i] == sorted_seq[i / 2]
  ensures forall i: int :: ((0 <= i && i < |s|) && i % 2 != 0) ==> strange[i] == sorted_seq[|s| - (i - 1) / 2 - 1]
{
  sorted_seq := sort(s);
  strange := zigzag(sorted_seq);
}
