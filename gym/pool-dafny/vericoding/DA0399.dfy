//== preamble
ghost predicate valid_brother_numbers(a: int, b: int)
{
  ((1 <= a && a <= 3) && (1 <= b && b <= 3)) && a != b
}

ghost function late_brother(a: int, b: int): int
  requires valid_brother_numbers(a, b)
{
  (6 - a) - b
}

ghost predicate is_valid_result(a: int, b: int, result: int)
{
  valid_brother_numbers(a, b) ==> ((1 <= result && result <= 3) && (result != a && result != b))
}
//== signature
method solve(a: i64, b: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 3
  requires 1 <= b
  requires b <= 3
  requires a != b
  ensures is_valid_result(a, b, result)
  ensures result == late_brother(a, b)
//== solution
method solve(a: i64, b: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 3
  requires 1 <= b
  requires b <= 3
  requires a != b
  ensures is_valid_result(a, b, result)
  ensures result == late_brother(a, b)
{
  result := (6 - a) - b;
}
