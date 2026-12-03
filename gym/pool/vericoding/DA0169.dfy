// intent: Find the minimum cost to obtain logs of lengths 1, 2, 3, ..., n. We can purchase logs of lengths 1, 2, 3, ..., n+1 (each costing 1 unit), cut them into smaller pieces, and discard unwanted pieces.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0169 (apps apps_test_826; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(n: int)
{
  n >= 1
}

ghost predicate IsOptimalSavings(n: int, savings: int)
  requires n >= 1
{
  savings >= 0 &&
  (2 + savings) * (savings + 1) / 2 > n + 1 &&
  (savings == 0 || (2 + (savings - 1)) * savings / 2 <= n + 1)
}

ghost predicate IsMinimalSavings(n: int, savings: int)
  requires n >= 1
{
  IsOptimalSavings(n, savings) &&
  (forall j :: j >= 0 && j < savings ==> (2 + j) * (j + 1) / 2 <= n + 1)
}

ghost function OptimalCost(n: int, savings: int): int
  requires n >= 1
  requires IsOptimalSavings(n, savings)
{
  n - savings + 1
}
//== signature
method solve(n: int) returns (result: int)
  requires ValidInput(n)
  ensures result >= 1
  ensures result <= n
  ensures exists savings :: IsMinimalSavings(n, savings) && result == OptimalCost(n, savings)
//== solution
// none in vericoding's repository
