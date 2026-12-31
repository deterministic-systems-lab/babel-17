//== preamble
ghost predicate is_sorted(s: seq<int>)
{
  forall i: int, j: int :: ((0 <= i && i < j) && j < |s|) ==> s[i] <= s[j]
}

ghost function rotate_right(arr: seq<int>, k: int): seq<int>
  requires 0 <= k && k <= |arr|
{
  if |arr| == 0 then arr
  else if k == 0 then arr
  else arr[|arr| - k..] + arr[..|arr| - k]
}
//== signature
method move_one_ball(arr: vec<i64>) returns (result: bool)
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < |arr|) ==> arr[i] != arr[j]
  ensures |arr| == 0 ==> result == true
  ensures result == true ==> (|arr| == 0 || exists k: int :: (0 <= k && k < |arr|) && is_sorted(rotate_right(arr, k)))
  ensures result == false ==> forall k: int :: (0 <= k && k < |arr|) ==> !is_sorted(rotate_right(arr, k))
//== solution
lemma chain(s: seq<int>, i: int, j: int)
  requires forall t: int :: 0 <= t < |s| - 1 ==> s[t] <= s[t + 1]
  requires 0 <= i <= j < |s|
  ensures s[i] <= s[j]
  decreases j - i
{
  if i < j {
    chain(s, i + 1, j);
  }
}

lemma adjacent_sorted(s: seq<int>)
  requires forall t: int :: 0 <= t < |s| - 1 ==> s[t] <= s[t + 1]
  ensures is_sorted(s)
{
  forall i: int, j: int | 0 <= i < j < |s|
    ensures s[i] <= s[j]
  {
    chain(s, i, j);
  }
}

// the port's second spec, rot_sorted: the rotation r, built as rotate_right builds it, is sorted
// when each element is at most the next
method rot_sorted(arr: vec<i64>, k: i64) returns (b: bool)
  requires 0 <= k && k <= |arr|
  ensures b == is_sorted(rotate_right(arr, k))
{
  var n := |arr|;
  var r: seq<int> := if n == 0 || k == 0 then arr else arr[n - k..] + arr[..n - k];
  assert r == rotate_right(arr, k);
  var i := 0;
  while i + 1 < n && r[i] <= r[i + 1]
    invariant |r| == n && 0 <= i && (i == 0 || i < n)
    invariant forall t: int :: 0 <= t < i ==> r[t] <= r[t + 1]
    decreases n - i
  {
    i := i + 1;
  }
  if i + 1 < n {
    assert r[i] > r[i + 1];
    return false;
  }
  adjacent_sorted(r);
  return true;
}

method move_one_ball(arr: vec<i64>) returns (result: bool)
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < |arr|) ==> arr[i] != arr[j]
  ensures |arr| == 0 ==> result == true
  ensures result == true ==> (|arr| == 0 || exists k: int :: (0 <= k && k < |arr|) && is_sorted(rotate_right(arr, k)))
  ensures result == false ==> forall k: int :: (0 <= k && k < |arr|) ==> !is_sorted(rotate_right(arr, k))
{
  var n := |arr|;
  if n == 0 {
    return true;
  }
  var k := 0;
  while k < n
    invariant 0 <= k <= n
    invariant forall m: int :: 0 <= m < k ==> !is_sorted(rotate_right(arr, m))
    decreases n - k
  {
    var b := rot_sorted(arr, k);
    if b {
      return true;
    }
    k := k + 1;
  }
  return false;
}
