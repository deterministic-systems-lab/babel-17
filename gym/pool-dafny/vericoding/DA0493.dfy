//== preamble
ghost function max(x: int, y: int): int
{
  if x >= y then x else y
}

ghost function uncovered_length(a: int, b: int): int
{
  max(0, a - 2 * b)
}
//== signature
method solve(a: i64, b: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 100
  requires 1 <= b
  requires b <= 100
  ensures result >= 0
  ensures result == uncovered_length(a, b)
  ensures result == (if a > 2 * b then a - 2 * b else 0)
//== solution
method solve(a: i64, b: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 100
  requires 1 <= b
  requires b <= 100
  ensures result >= 0
  ensures result == uncovered_length(a, b)
  ensures result == (if a > 2 * b then a - 2 * b else 0)
{
  if a > 2 * b {
    result := a - 2 * b;
  } else {
    result := 0;
  }
}
