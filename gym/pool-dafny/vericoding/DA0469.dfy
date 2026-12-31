//== preamble
ghost function sum_even_indices(arr: seq<int>, start: int): int
  requires 0 <= start && start <= |arr|
  decreases |arr| - start
{
  if start == |arr| then 0 else (if start % 2 == 0 then arr[start] else 0) + sum_even_indices(arr, start + 1)
}

ghost function sum_odd_indices(arr: seq<int>, start: int): int
  requires 0 <= start && start <= |arr|
  decreases |arr| - start
{
  if start == |arr| then 0 else (if start % 2 == 1 then arr[start] else 0) + sum_odd_indices(arr, start + 1)
}

ghost function count_helper(arr: seq<int>, i: int, count1: int, count2: int, temp1: int, temp2: int): int
  requires 0 <= i && i <= |arr|
  decreases |arr| - i
{
  if i == |arr| then
    0
  else
    (if i % 2 == 0 then
       (if (temp1 + count2) - temp2 == ((temp2 + count1) - temp1) - arr[i] then 1 else 0)
     else
       (if ((temp1 + count2) - temp2) - arr[i] == (temp2 + count1) - temp1 then 1 else 0))
    + count_helper(arr, i + 1, count1, count2,
                   if i % 2 == 0 then temp1 + arr[i] else temp1,
                   if i % 2 == 1 then temp2 + arr[i] else temp2)
}

ghost function count_balanced_removals(arr: seq<int>): int
{
  if |arr| == 0 then 0 else count_helper(arr, 0, sum_even_indices(arr, 0), sum_odd_indices(arr, 0), 0, 0)
}
//== signature
method solve(arr: vec<i64>, n: i64) returns (result: i64)
  requires n >= 1
  requires |arr| == n
  requires forall i: int :: 0 <= i && i < n ==> arr[i] >= 1
  requires in_i64(sum_even_indices(arr, 0) + sum_odd_indices(arr, 0))
  ensures 0 <= result
  ensures result <= n
  ensures result == count_balanced_removals(arr)
//== solution
method solve(arr: vec<i64>, n: i64) returns (result: i64)
  requires n >= 1
  requires |arr| == n
  requires forall i: int :: 0 <= i && i < n ==> arr[i] >= 1
  requires in_i64(sum_even_indices(arr, 0) + sum_odd_indices(arr, 0))
  ensures 0 <= result
  ensures result <= n
  ensures result == count_balanced_removals(arr)
{
  var c1 := 0;
  var c2 := 0;
  var i := n;
  while i > 0
    invariant 0 <= i <= n
    invariant c1 == sum_even_indices(arr, i)
    invariant c2 == sum_odd_indices(arr, i)
    decreases i
  {
    if (i - 1) % 2 == 0 {
      c1 := c1 + arr[i - 1];
    } else {
      c2 := c2 + arr[i - 1];
    }
    i := i - 1;
  }
  var t1 := 0;
  var t2 := 0;
  var res := 0;
  var j := 0;
  while j < n
    invariant 0 <= j <= n
    invariant 0 <= res <= j
    invariant res + count_helper(arr, j, c1, c2, t1, t2) == count_balanced_removals(arr)
    decreases n - j
  {
    var x := arr[j];
    if j % 2 == 0 {
      if (t1 + c2) - t2 == ((t2 + c1) - t1) - x {
        res := res + 1;
      }
      t1 := t1 + x;
    } else {
      if ((t1 + c2) - t2) - x == (t2 + c1) - t1 {
        res := res + 1;
      }
      t2 := t2 + x;
    }
    j := j + 1;
  }
  return res;
}
