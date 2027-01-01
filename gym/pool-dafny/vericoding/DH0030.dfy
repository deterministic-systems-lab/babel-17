//== preamble
//== signature
method sort_seq_pred(s: vec<i64>, p: vec<bool>) returns (sorted_seq: vec<i64>)
  requires |s| == |p|
  ensures |sorted_seq| == |s|
  ensures forall i: int, j: int :: (((0 <= i && i < j) && j < |sorted_seq|) && (p[i] && p[j])) ==> sorted_seq[i] <= sorted_seq[j]
  ensures multiset(s) == multiset(sorted_seq)
  ensures forall i: int :: ((0 <= i && i < |s|) && !p[i]) ==> sorted_seq[i] == s[i]
//== solution
method sort_seq_pred(s: vec<i64>, p: vec<bool>) returns (sorted_seq: vec<i64>)
  requires |s| == |p|
  ensures |sorted_seq| == |s|
  ensures forall i: int, j: int :: (((0 <= i && i < j) && j < |sorted_seq|) && (p[i] && p[j])) ==> sorted_seq[i] <= sorted_seq[j]
  ensures multiset(s) == multiset(sorted_seq)
  ensures forall i: int :: ((0 <= i && i < |s|) && !p[i]) ==> sorted_seq[i] == s[i]
{
  // exchange sort over the selected positions: after step i, position i holds the least selected
  // element from i on
  var n := |s|;
  var v := s;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |v| == n
    invariant multiset(s) == multiset(v)
    invariant forall k: int :: 0 <= k < n && !p[k] ==> v[k] == s[k]
    invariant forall x: int, y: int :: 0 <= x < i <= y < n && p[x] && p[y] ==> v[x] <= v[y]
    invariant forall x: int, y: int :: 0 <= x < y < i && p[x] && p[y] ==> v[x] <= v[y]
    decreases n - i
  {
    var j := i + 1;
    while j < n
      invariant i < j <= n
      invariant |v| == n
      invariant multiset(s) == multiset(v)
      invariant forall k: int :: 0 <= k < n && !p[k] ==> v[k] == s[k]
      invariant forall x: int, y: int :: 0 <= x < i <= y < n && p[x] && p[y] ==> v[x] <= v[y]
      invariant forall x: int, y: int :: 0 <= x < y < i && p[x] && p[y] ==> v[x] <= v[y]
      invariant forall y: int :: i < y < j && p[i] && p[y] ==> v[i] <= v[y]
      decreases n - j
    {
      if p[i] && p[j] && v[i] > v[j] {
        var tmp := v[i];
        v := v[i := v[j]][j := tmp];
      }
      j := j + 1;
    }
    i := i + 1;
  }
  sorted_seq := v;
}
