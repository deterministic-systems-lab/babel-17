// intent: This task requires implementing a method that generates a sequence of natural numbers based on position-dependent calculations. For each position i (0-indexed), if (i+1) is even, the element should be the factorial of (i+1); if (i+1) is odd, the element should be the sum of integers from 1 to (i+1).
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0108 (humaneval humaneval_106; MIT), solved by 6 of 9 models
//== preamble
ghost function factorial(n: nat): nat
{
    if n <= 1 then 1 else n * factorial(n - 1)
}

ghost function sum_range(n: nat): nat
{
    if n == 0 then 0 else n + sum_range(n - 1)
}

ghost predicate ValidResult(n: nat, result: seq<nat>)
{
    |result| == n &&
    forall i :: 0 <= i < n ==> 
        (if (i + 1) % 2 == 0 then result[i] == factorial(i + 1)
         else result[i] == sum_range(i + 1))
}
//== signature
method f(n: nat) returns (result: seq<nat>)
    ensures ValidResult(n, result)
//== solution
method f(n: nat) returns (result: seq<nat>)
    ensures ValidResult(n, result)

{
  result := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |result| == i
    invariant forall j :: 0 <= j < i ==> 
      (if (j + 1) % 2 == 0 then result[j] == factorial(j + 1)
       else result[j] == sum_range(j + 1))
  {
    if (i + 1) % 2 == 0 {
      result := result + [factorial(i + 1)];
    } else {
      result := result + [sum_range(i + 1)];
    }
    i := i + 1;
  }
}
