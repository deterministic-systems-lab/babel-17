//== preamble
ghost function seq_min(s: seq<int>): int
  requires |s| > 0
  decreases |s|
{
  if |s| == 1
  then s[0]
  else
    // the port's seq_min (drop s 1), named once: compiled for check 4, the port's two calls take
    // exponential time, where B17's interpreter memoizes them
    var rest := seq_min(s[1..]);
    if s[0] <= rest then s[0] else rest
}

ghost predicate valid_input(arr: seq<int>)
{
  |arr| >= 2
  && exists i: int, j: int ::
       ((0 <= i && i < j) && j < |arr|)
       && (arr[i] == arr[j] && arr[j] == seq_min(arr))
}
//== signature
method solve(arr: vec<i64>) returns (result: i64)
  requires valid_input(arr)
  ensures result > 0
  ensures result <= |arr| - 1
  ensures exists i: int, j: int ::
            ((0 <= i && i < j) && j < |arr|)
            && ((arr[i] == arr[j] && arr[j] == seq_min(arr)) && j - i == result)
  ensures forall i: int, j: int ::
            ((0 <= i && i < j) && j < |arr|) && (arr[i] == arr[j] && arr[j] == seq_min(arr))
            ==> j - i >= result
//== solution
lemma min_le(s: seq<int>, k: int)
  requires |s| > 0
  requires 0 <= k && k < |s|
  ensures seq_min(s) <= s[k]
  decreases |s|
{
  if |s| > 1 && k > 0 {
    min_le(s[1..], k - 1);
    assert s[1..][k - 1] == s[k];
  }
}

lemma min_ge(s: seq<int>, m: int)
  requires |s| > 0
  requires forall k: int :: 0 <= k && k < |s| ==> m <= s[k]
  ensures m <= seq_min(s)
  decreases |s|
{
  if |s| > 1 {
    assert forall k: int :: 0 <= k && k < |s[1..]| ==> s[1..][k] == s[k + 1];
    min_ge(s[1..], m);
  }
}

method solve(arr: vec<i64>) returns (result: i64)
  requires valid_input(arr)
  ensures result > 0
  ensures result <= |arr| - 1
  ensures exists i: int, j: int ::
            ((0 <= i && i < j) && j < |arr|)
            && ((arr[i] == arr[j] && arr[j] == seq_min(arr)) && j - i == result)
  ensures forall i: int, j: int ::
            ((0 <= i && i < j) && j < |arr|) && (arr[i] == arr[j] && arr[j] == seq_min(arr))
            ==> j - i >= result
{
  var n := |arr|;
  var mi := 0;
  var i := 1;
  while i < n
    invariant 1 <= i <= n
    invariant 0 <= mi < i
    invariant forall k: int :: 0 <= k < i ==> arr[mi] <= arr[k]
  {
    if arr[i] < arr[mi] {
      mi := i;
    }
    i := i + 1;
  }
  var m := arr[mi];
  min_le(arr, mi);
  min_ge(arr, m);
  assert m == seq_min(arr);
  var prev := -1;
  var res := n;
  ghost var ga, gb := 0, 0;
  var j := 0;
  while j < n
    invariant 0 <= j <= n
    invariant -1 <= prev < j
    invariant prev >= 0 ==> arr[prev] == m
    invariant forall k: int :: prev < k < j ==> arr[k] != m
    invariant 1 <= res <= n
    invariant forall a: int, b: int :: 0 <= a < b < j && arr[a] == m && arr[b] == m ==> b - a >= res
    invariant res < n ==> 0 <= ga < gb < j && arr[ga] == m && arr[gb] == m && gb - ga == res
  {
    if arr[j] == m {
      if prev >= 0 && j - prev < res {
        res := j - prev;
        ga, gb := prev, j;
      }
      prev := j;
    }
    j := j + 1;
  }
  ghost var a, b :| ((0 <= a && a < b) && b < |arr|) && (arr[a] == arr[b] && arr[b] == seq_min(arr));
  assert b - a >= res;
  result := res;
}
