// intent: Given q queries with numbers n_i, find the maximum number of edges in a simple undirected graph with n_i vertices where at least half of the edges are bridges. A bridge is an edge whose removal increases the number of connected components in the graph.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0389 (apps apps_test_2080; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(n: int) {
  1 <= n <= 2000000000
}

ghost predicate ValidOutput(n: int, result: int) {
  result >= 0 &&
  result >= n - 1 &&
  result <= n * (n - 1) / 2
}

ghost function ComputeExpectedResult(n: int): int
  requires ValidInput(n)
{
  var quad_solv_numerator := isqrt(8*n + 1) - 1;
  var x := quad_solv_numerator / 2;
  var y := x + 1;
  var xed := x * (x - 1) / 2 + n - x;
  var ybr := n - y;
  var yed := 2 * ybr;
  if xed > yed then xed else yed
}

ghost function isqrt(n: int): int
  requires n >= 0
  ensures isqrt(n) >= 0
  ensures isqrt(n) * isqrt(n) <= n
  ensures (isqrt(n) + 1) * (isqrt(n) + 1) > n
{
  if n == 0 then 0
  else if n == 1 then 1
  else if n <= 3 then 1
  else
    var guess := n / 2;
    var low := 0;
    var high := guess + 1;
    isqrt_helper(n, low, high)
}
//== signature
method solve(n: int) returns (result: int)
  requires ValidInput(n)
  ensures ValidOutput(n, result)
  ensures result == ComputeExpectedResult(n)
//== solution
// none in vericoding's repository
