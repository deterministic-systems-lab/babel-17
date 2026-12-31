//== preamble
ghost predicate valid_input(n: int, a: seq<int>)
{
  ((n >= 1 && |a| == n)
   && ((forall i: int :: (0 <= i && i < n) ==> (1 <= a[i] && a[i] <= n))
       && (forall i: int, j: int :: ((0 <= i && i < j) && j < n) ==> a[i] != a[j])))
}

ghost predicate valid_output(n: int, result: int)
{
  0 <= result && result <= n
}

ghost function reversed_array(a: seq<int>): seq<int>
  requires |a| >= 1
{
  seq(|a|, i requires 0 <= i < |a| => a[(|a| - 1) - i])
}

ghost predicate has_increasing_pair(ar: seq<int>)
{
  exists i: int :: (1 <= i && i < |ar|) && ar[i] > ar[i - 1]
}

ghost function min_index_helper(ar: seq<int>, n: int, i: int): int
  requires |ar| == n
  requires 1 <= i && i <= n
  decreases n - i
{
  if i == n then n
  else if ar[i] > ar[i - 1] then i
  else min_index_helper(ar, n, i + 1)
}

ghost function min_index(ar: seq<int>, n: int): int
  requires |ar| == n
  requires n >= 1
  requires has_increasing_pair(ar)
{
  min_index_helper(ar, n, 1)
}

ghost function correct_result(n: int, a: seq<int>): int
  requires valid_input(n, a)
{
  if has_increasing_pair(reversed_array(a))
  then n - min_index(reversed_array(a), n)
  else 0
}
//== signature
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires n >= 1
  requires |a| == n
  requires forall i: int :: (0 <= i && i < n) ==> (1 <= a[i] && a[i] <= n)
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < n) ==> a[i] != a[j]
  ensures valid_output(n, result)
  ensures result == correct_result(n, a)
//== solution
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires n >= 1
  requires |a| == n
  requires forall i: int :: (0 <= i && i < n) ==> (1 <= a[i] && a[i] <= n)
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < n) ==> a[i] != a[j]
  ensures valid_output(n, result)
  ensures result == correct_result(n, a)
{
  ghost var ar := reversed_array(a);
  assert |ar| == n;
  var i := 1;
  while i < n && a[n - 1 - i] <= a[n - i]
    invariant 1 <= i <= n
    invariant min_index_helper(ar, n, 1) == min_index_helper(ar, n, i)
    invariant forall k: int :: 1 <= k < i ==> ar[k] <= ar[k - 1]
    decreases n - i
  {
    assert ar[i] == a[n - 1 - i] && ar[i - 1] == a[n - i];
    i := i + 1;
  }
  if i == n {
    assert !has_increasing_pair(ar);
    return 0;
  }
  assert ar[i] == a[n - 1 - i] && ar[i - 1] == a[n - i];
  assert has_increasing_pair(ar);
  return n - i;
}
