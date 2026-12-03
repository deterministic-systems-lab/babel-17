// intent: Find the smallest positive integer x such that (x div k) × (x mod k) = n, where x div k is integer division and x mod k is the remainder.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0192 (apps apps_test_960; MIT), solved by 5 of 9 models
//== preamble
ghost predicate ValidInput(n: int, k: int) {
  n >= 1 && k >= 2
}

ghost predicate SatisfiesConstraint(x: int, n: int, k: int) {
  x > 0 && k > 0 && (x / k) * (x % k) == n
}
//== signature
method solve(n: int, k: int) returns (result: int)
  requires ValidInput(n, k)
  ensures result > 0
  ensures SatisfiesConstraint(result, n, k)
  ensures forall x :: x > 0 && (x / k) * (x % k) == n ==> result <= x
//== solution
// none in vericoding's repository
