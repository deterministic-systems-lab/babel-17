// intent: This task involves computing the derivative of a polynomial given its coefficients. Given a sequence of coefficients where xs[i] represents the coefficient of x^i, the method should return the derivative coefficients where [a₀, a₁, a₂, ...] becomes [a₁, 2a₂, 3a₃, ...].
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0064 (humaneval humaneval_062; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(xs: seq<int>)
{
    true  // Any sequence of coefficients is valid input
}

ghost function DerivativeLength(xs: seq<int>): nat
{
    if |xs| <= 1 then 0 else |xs| - 1
}

ghost predicate CorrectDerivativeCoefficients(xs: seq<int>, result: seq<int>)
{
    (|xs| <= 1 ==> result == []) &&
    (|xs| > 1 ==> (|result| == |xs| - 1 && 
                  (forall j :: 0 <= j < |result| ==> result[j] == (j + 1) * xs[j + 1])))
}
//== signature
method derivative(xs: seq<int>) returns (result: seq<int>)
    requires ValidInput(xs)
    ensures CorrectDerivativeCoefficients(xs, result)
    ensures |result| == DerivativeLength(xs)
//== solution
method derivative(xs: seq<int>) returns (result: seq<int>)
    requires ValidInput(xs)
    ensures CorrectDerivativeCoefficients(xs, result)
    ensures |result| == DerivativeLength(xs)

{
  if |xs| <= 1 {
    result := [];
  } else {
    result := [];
    var i := 0;
    while i < |xs| - 1
      invariant 0 <= i <= |xs| - 1
      invariant |result| == i
      invariant forall j :: 0 <= j < i ==> result[j] == (j + 1) * xs[j + 1]
    {
      result := result + [(i + 1) * xs[i + 1]];
      i := i + 1;
    }
  }
}
