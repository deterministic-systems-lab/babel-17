//== preamble
ghost predicate valid_input(a: seq<int>)
{
  forall i: int :: 0 <= i && i < |a| ==> a[i] > 0
}

ghost function count_factors_of_two(n: int): int
  requires n > 0
  decreases n
{
  if n % 2 == 0 then 1 + count_factors_of_two(n / 2) else 0
}

ghost function sum_factors(a: seq<int>, i: int): int
  requires 0 <= i && i <= |a|
  requires forall j: int :: 0 <= j && j < |a| ==> a[j] > 0
  decreases |a| - i
{
  if i == |a| then 0 else count_factors_of_two(a[i]) + sum_factors(a, i + 1)
}

ghost function max_operations(a: seq<int>): int
  requires valid_input(a)
{
  sum_factors(a, 0)
}
//== signature
method solve(a: vec<i64>) returns (result: i64)
  requires valid_input(a)
  requires forall i: int :: 0 <= i && i < |a| ==> in_i64(sum_factors(a, i))
  ensures result >= 0
  ensures result == max_operations(a)
//== solution
function factors_of_two(x: int): int
  requires x > 0
  ensures factors_of_two(x) == count_factors_of_two(x)
  ensures factors_of_two(x) >= 0
  decreases x
{
  if x % 2 == 0 then 1 + factors_of_two(x / 2) else 0
}

method solve(a: vec<i64>) returns (result: i64)
  requires valid_input(a)
  requires forall i: int :: 0 <= i && i < |a| ==> in_i64(sum_factors(a, i))
  ensures result >= 0
  ensures result == max_operations(a)
{
  var i := |a|;
  var acc := 0;
  while i > 0
    invariant 0 <= i <= |a|
    invariant acc >= 0
    invariant acc == sum_factors(a, i)
    decreases i
  {
    var c := factors_of_two(a[i - 1]);
    acc := c + acc;
    i := i - 1;
  }
  if |a| > 0 {
    assert in_i64(sum_factors(a, 0));
  }
  result := acc;
}
