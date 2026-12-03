// intent: Given n people sitting in a circle numbered 1 to n, person 1 starts with a ball and chooses a positive integer k ≤ n. The ball is passed to the k-th neighbor in clockwise direction repeatedly until it returns to person 1. The fun value is the sum of all unique person IDs who touched the ball during this process. Find all possible fun values for all valid choices of k.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0314 (apps apps_test_1617; MIT), solved by 6 of 9 models
//== preamble
ghost function f(n: int, x: int): int
  requires x > 0 && n >= x && n % x == 0
{
  var y := n / x;
  y + x * y * (y - 1) / 2
}

ghost predicate IsDivisor(d: int, n: int)
{
  d > 0 && n % d == 0
}

ghost predicate IsSorted(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
}

ghost predicate NoDuplicates(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}
//== signature
method solve(n: int) returns (result: seq<int>)
  requires n >= 2
  ensures NoDuplicates(result)
  ensures IsSorted(result)
  ensures forall v :: v in result <==> exists d :: IsDivisor(d, n) && v == f(n, d)
  ensures |result| > 0
//== solution
// none in vericoding's repository
