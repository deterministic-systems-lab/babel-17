// intent: function_signature: def tri(n: int) -> List[int] Everyone knows Fibonacci sequence, it was studied deeply by mathematicians in the last couple centuries. However, what people don't know is Tribonacci sequence. Tribonacci sequence is defined by the recurrence: tri(1) = 3 tri(n) = 1 + n / 2, if n is even. tri(n) = tri(n - 1) + tri(n - 2) + tri(n + 1), if n is odd. For example: tri(2) = 1 + (2 / 2) = 2 tri(4) = 3 tri(3) = tri(2) + tri(1) + tri(4) = 2 + 3 + 3 = 8 You are given a non-negative integer number n, you have to a return a list of the first n + 1 numbers of the Tribonacci sequence.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0133 (humaneval humaneval_130_tri; MIT), solved by 6 of 9 models
//== preamble
ghost function tri(n: nat): nat
  decreases if n % 2 == 0 then 0 else n
{
  if n == 1 then 3
  else if n % 2 == 0 then 1 + n / 2
  else tri(n - 1) + tri(n - 2) + tri(n + 1)
}
//== signature
method Tribonacci(n: nat) returns (result: seq<nat>)

  ensures |result| == n + 1
  ensures forall i :: 0 <= i <= n ==> result[i] == tri(i)
//== solution
method Tribonacci(n: nat) returns (result: seq<nat>)

  ensures |result| == n + 1
  ensures forall i :: 0 <= i <= n ==> result[i] == tri(i)

{
  result := [];
  var i := 0;
  while i <= n
    invariant 0 <= i <= n + 1
    invariant |result| == i
    invariant forall j :: 0 <= j < i ==> result[j] == tri(j)
  {
    result := result + [tri(i)];
    i := i + 1;
  }
}
