//== preamble
ghost function count(hi: int, s: seq<int>): int
  requires 0 <= hi && hi <= |s|
  decreases hi
{
  if hi == 0
  then 0
  else if tmod(s[hi - 1], 2) == 0 then 1 + count(hi - 1, s) else count(hi - 1, s)
}
//== signature
method compute_count(count_index: i64, a: vec<i64>, b: vec<i64>) returns (p: i64)
  requires count_index >= 0
  requires count_index == 0 || (|a| == |b| && (1 <= count_index && count_index <= |a|))
  ensures p >= 0
  ensures p == count(count_index, a)
//== solution
method compute_count(count_index: i64, a: vec<i64>, b: vec<i64>) returns (p: i64)
  requires count_index >= 0
  requires count_index == 0 || (|a| == |b| && (1 <= count_index && count_index <= |a|))
  ensures p >= 0
  ensures p == count(count_index, a)
{
  var c := 0;
  var i := 0;
  while i < count_index
    invariant 0 <= i <= count_index
    invariant 0 <= c <= i
    invariant c == count(i, a)
  {
    if tmod(a[i], 2) == 0 {
      c := c + 1;
    }
    i := i + 1;
  }
  p := c;
}
