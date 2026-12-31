//== preamble
ghost function min(x: int, y: int): int
{
  if x <= y then x else y
}

ghost function max_recipe_units(a: int, b: int, c: int): int
  requires b >= 0
  requires c >= 0
{
  min(a, min(b / 2, c / 4))
}

ghost function total_fruits_used(units: int): int
{
  units * 7
}
//== signature
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 1000
  requires 1 <= b
  requires b <= 1000
  requires 1 <= c
  requires c <= 1000
  ensures result == total_fruits_used(max_recipe_units(a, b, c))
  ensures result >= 0
//== solution
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 1000
  requires 1 <= b
  requires b <= 1000
  requires 1 <= c
  requires c <= 1000
  ensures result == total_fruits_used(max_recipe_units(a, b, c))
  ensures result >= 0
{
  var units := a;
  if b / 2 < units {
    units := b / 2;
  }
  if c / 4 < units {
    units := c / 4;
  }
  result := units * 7;
}
