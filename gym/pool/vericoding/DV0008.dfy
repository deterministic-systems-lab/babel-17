// intent: /* This task requires writing a Dafny method of which given a number n and divisor d, it counts all the number that is smaller than n whose sum of digits is divisible by d. -----Input----- The input consists of two nat: n: nat d: nat where d > 0 -----Output----- The output is a natural number: Ensure this match the count that satisfy the property. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0008 (verina verina_advanced_9_task; MIT), solved by 7 of 8 models
//== preamble
ghost function SumOfDigits(x: nat): nat
    decreases x
{
    if x == 0 then 0 else (x % 10) + SumOfDigits(x / 10)
}

ghost predicate IsSumDivisibleBy(x: nat, d: nat)
    requires d > 0
{
    (SumOfDigits(x) % d) == 0
}
//== signature
method CountSumDivisibleBy(n: nat, d: nat) returns (result: nat)
    requires d > 0
    ensures result <= n
//== solution
method CountSumDivisibleBy(n: nat, d: nat) returns (result: nat)
    requires d > 0
    ensures result <= n

{
  result := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant result <= i
  {
    i := i + 1;
    if IsSumDivisibleBy(i, d) {
      result := result + 1;
    }
  }
}
