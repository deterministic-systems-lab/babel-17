//== preamble
ghost predicate valid_input(m: int)
{
  1 <= m && m <= 23
}

ghost function hours_until_new_year(m: int): int
  requires valid_input(m)
{
  48 - m
}

ghost predicate valid_output(m: int, result: int)
  requires valid_input(m)
{
  result == hours_until_new_year(m) && (25 <= result && result <= 47)
}
//== signature
method solve(m: i64) returns (result: i64)
  requires 1 <= m
  requires m <= 23
  ensures valid_output(m, result)
//== solution
method solve(m: i64) returns (result: i64)
  requires 1 <= m
  requires m <= 23
  ensures valid_output(m, result)
{
  result := 48 - m;
}
