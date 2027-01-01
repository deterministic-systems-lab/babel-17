//== preamble
ghost function required_performance(r: int, g: int): int
{
  2 * g - r
}

ghost predicate correct_result(r: int, g: int, p: int)
{
  r + p == 2 * g
}
//== signature
method solve(r: i64, g: i64) returns (result: i64)
  requires 0 <= r
  requires r <= 4500
  requires 0 <= g
  requires g <= 4500
  ensures result == required_performance(r, g)
  ensures correct_result(r, g, result)
//== solution
method solve(r: i64, g: i64) returns (result: i64)
  requires 0 <= r
  requires r <= 4500
  requires 0 <= g
  requires g <= 4500
  ensures result == required_performance(r, g)
  ensures correct_result(r, g, result)
{
  result := 2 * g - r;
}
