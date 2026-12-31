//== preamble
ghost function derivative_length(xs: seq<int>): int
{
  if |xs| <= 1 then 0 else |xs| - 1
}

ghost predicate correct_derivative_coefficients(xs: seq<int>, result: seq<int>)
{
  (|xs| <= 1 ==> result == [])
  && (|xs| > 1 ==> (|result| == |xs| - 1 && (forall j: int :: (0 <= j && j < |result|) ==> result[j] == (j + 1) * xs[j + 1])))
}
//== signature
method derivative(xs: vec<i64>) returns (result: vec<i64>)
  requires forall j: int {:trigger xs[j + 1]} :: (0 <= j && j < |xs| - 1) ==> in_i64((j + 1) * xs[j + 1])
  ensures correct_derivative_coefficients(xs, result)
  ensures |result| == derivative_length(xs)
//== solution
method derivative(xs: vec<i64>) returns (result: vec<i64>)
  requires forall j: int {:trigger xs[j + 1]} :: (0 <= j && j < |xs| - 1) ==> in_i64((j + 1) * xs[j + 1])
  ensures correct_derivative_coefficients(xs, result)
  ensures |result| == derivative_length(xs)
{
  if |xs| <= 1 {
    return [];
  }
  var r: seq<i64> := [];
  var i := 0;
  while i < |xs| - 1
    invariant 0 <= i <= |xs| - 1
    invariant |r| == i
    invariant forall j: int :: 0 <= j < i ==> r[j] == (j + 1) * xs[j + 1]
  {
    assert in_i64((i + 1) * xs[i + 1]);
    r := r + [(i + 1) * xs[i + 1]];
    i := i + 1;
  }
  result := r;
}
