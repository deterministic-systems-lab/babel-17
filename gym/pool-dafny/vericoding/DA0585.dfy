//== preamble
ghost function remaining_farm_area(a: int, b: int): int
  requires (a >= 2 && b >= 2) && (a <= 100 && b <= 100)
{
  a * b - a - b + 1
}
//== signature
method solve(a: i64, b: i64) returns (result: i64)
  requires a >= 2
  requires a <= 100
  requires b >= 2
  requires b <= 100
  ensures result == remaining_farm_area(a, b)
  ensures result >= 0
//== solution
method solve(a: i64, b: i64) returns (result: i64)
  requires a >= 2
  requires a <= 100
  requires b >= 2
  requires b <= 100
  ensures result == remaining_farm_area(a, b)
  ensures result >= 0
{
  assert a * b - a - b + 1 == (a - 1) * (b - 1);
  assert (a - 1) * (b - 1) >= 0;
  result := a * b - a - b + 1;
}
