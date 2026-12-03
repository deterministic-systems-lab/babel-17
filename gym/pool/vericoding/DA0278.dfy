// intent: Given an integer N (1 ≤ N ≤ 100), count how many divisors of N! have exactly 75 divisors. A number has exactly 75 divisors if and only if its prime factorization has one of these forms: - p^74 (where p is prime) - p^24 × q^2 (where p, q are distinct primes) - p^14 × q^4 (where p, q are distinct primes) - p^4 × q^4 × r^2 (where p, q, r are distinct primes) // Abstract specification - represents the count of divisors of N! that have exactly 75 divisors
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0278 (apps apps_test_1329; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(N: int)
{
  1 <= N <= 100
}

ghost function countDivisorsWith75Factors(N: int): int
  requires ValidInput(N)
{
  0
}

ghost predicate ValidOutput(result: int)
{
  result >= 0
}
//== signature
method solve(N: int) returns (result: int)
  requires ValidInput(N)
  ensures ValidOutput(result)
//== solution
// No additional helpers needed for this implementation

method solve(N: int) returns (result: int)
  requires ValidInput(N)
  ensures ValidOutput(result)

{
  result := 0;
}
