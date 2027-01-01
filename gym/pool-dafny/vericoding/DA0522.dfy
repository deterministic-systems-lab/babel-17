//== preamble
ghost predicate correct_output(x: int, a: int, result: int)
{
  result == (if x < a then 0 else 10)
}
//== signature
method solve(x: i64, a: i64) returns (result: i64)
  requires 0 <= x
  requires x <= 9
  requires 0 <= a
  requires a <= 9
  ensures correct_output(x, a, result)
//== solution
method solve(x: i64, a: i64) returns (result: i64)
  requires 0 <= x
  requires x <= 9
  requires 0 <= a
  requires a <= 9
  ensures correct_output(x, a, result)
{
  if x < a {
    result := 0;
  } else {
    result := 10;
  }
}
