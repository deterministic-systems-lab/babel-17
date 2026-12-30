// intent: Given N test cases where M are "hard" (1900ms each, 1/2 success probability) and (N-M) are "easy" (100ms each, always succeed), find the expected total execution time across all submissions until one submission succeeds.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0629 (apps apps_test_4571; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(n: int, m: int) {
  1 <= n <= 100 && 1 <= m <= n && m <= 5
}

ghost function power(base: int, exp: int): int
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * power(base, exp - 1)
}

ghost function ExpectedTime(n: int, m: int): int
  requires ValidInput(n, m)
{
  (1900 * m + 100 * (n - m)) * power(2, m)
}
//== signature
method solve(n: int, m: int) returns (result: int)
  requires ValidInput(n, m)
  ensures result == ExpectedTime(n, m)
//== solution
// No helper functions or lemmas needed for the iterative implementation

method solve(n: int, m: int) returns (result: int)
  requires ValidInput(n, m)
  ensures result == ExpectedTime(n, m)

{
  // Compute power(2, m) iteratively
  var p := 1;
  var i := 0;
  
  while i < m
    invariant 0 <= i <= m
    invariant p == power(2, i)
    invariant ValidInput(n, m)
  {
    p := p * 2;
    i := i + 1;
  }
  
  assert p == power(2, m);
  
  // Compute the formula: (1900 * m + 100 * (n - m)) * power(2, m)
  var coefficient := 1900 * m + 100 * (n - m);
  result := coefficient * p;
  
  assert result == (1900 * m + 100 * (n - m)) * power(2, m);
  assert result == ExpectedTime(n, m);
}
