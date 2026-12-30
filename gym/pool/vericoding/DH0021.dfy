// intent: function_signature: def largest_divisor(n: int) -> int For a given number n, find the largest number that divides n evenly, smaller than n
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0021 (humaneval humaneval_024_largest-divisor; MIT), solved by 8 of 9 models
//== preamble

//== signature
method largest_divisor(n: int) returns (d : int)

  requires n > 1

  ensures 1 <= d < n
  ensures n % d == 0
  ensures forall k :: d < k < n ==> n % k != 0
//== solution
predicate isDivisor(n: int, d: int)
  requires n > 0 && d > 0
{
  n % d == 0
}

function largestDivisorBelow(n: int, k: int): int
  requires n > 1 && 1 <= k < n
  decreases k
{
  if k == 1 then 1
  else if n % k == 0 then k
  else largestDivisorBelow(n, k - 1)
}

lemma largestDivisorBelowProperties(n: int, k: int)
  requires n > 1 && 1 <= k < n
  ensures 1 <= largestDivisorBelow(n, k) <= k
  ensures n % largestDivisorBelow(n, k) == 0
  ensures forall j :: largestDivisorBelow(n, k) < j <= k ==> n % j != 0
  decreases k
{
  if k == 1 {
  } else if n % k == 0 {
  } else {
    largestDivisorBelowProperties(n, k - 1);
  }
}

method largest_divisor(n: int) returns (d : int)

  requires n > 1

  ensures 1 <= d < n
  ensures n % d == 0
  ensures forall k :: d < k < n ==> n % k != 0

{
  d := largestDivisorBelow(n, n - 1);
  largestDivisorBelowProperties(n, n - 1);
}
