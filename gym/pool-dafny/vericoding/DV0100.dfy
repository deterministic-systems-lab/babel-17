//== preamble
ghost function distinct_product(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 1
  else if s[|s| - 1] in s[..|s| - 1] then distinct_product(s[..|s| - 1])
  else distinct_product(s[..|s| - 1]) * s[|s| - 1]
}
//== signature
method unique_product(arr: vec<i64>) returns (result: i64)
  requires forall i: int {:trigger distinct_product(arr[..i + 1])} :: 0 <= i < |arr| ==> in_i64(distinct_product(arr[..i + 1]))
  ensures result == distinct_product(arr)
//== solution
lemma dp_step(s: seq<int>, i: int)
  requires 0 <= i < |s|
  ensures distinct_product(s[..i + 1]) == if s[i] in s[..i] then distinct_product(s[..i]) else distinct_product(s[..i]) * s[i]
{
  var t := s[..i + 1];
  assert t[..|t| - 1] == s[..i];
  assert t[|t| - 1] == s[i];
}

method unique_product(arr: vec<i64>) returns (result: i64)
  requires forall i: int {:trigger distinct_product(arr[..i + 1])} :: 0 <= i < |arr| ==> in_i64(distinct_product(arr[..i + 1]))
  ensures result == distinct_product(arr)
{
  var n := |arr|;
  var p: int := 1;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant p == distinct_product(arr[..i])
    invariant in_i64(p)
    decreases n - i
  {
    dp_step(arr, i);
    assert in_i64(distinct_product(arr[..i + 1]));
    if arr[i] !in arr[..i] {
      p := p * arr[i];
    }
    i := i + 1;
  }
  assert arr[..n] == arr;
  result := p;
}
