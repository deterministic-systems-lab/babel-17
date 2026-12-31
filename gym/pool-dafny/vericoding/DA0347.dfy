//== preamble
ghost predicate correct_solution(a: int, b: int, x: int, y: int)
{
  a == x + y && b == x - y
}
//== signature
method solve(a: i64, b: i64) returns (x: i64, y: i64)
  requires -100 <= a
  requires a <= 100
  requires -100 <= b
  requires b <= 100
  requires tmod(a + b, 2) == 0
  requires tmod(a - b, 2) == 0
  ensures correct_solution(a, b, x, y)
//== solution
method solve(a: i64, b: i64) returns (x: i64, y: i64)
  requires -100 <= a
  requires a <= 100
  requires -100 <= b
  requires b <= 100
  requires tmod(a + b, 2) == 0
  requires tmod(a - b, 2) == 0
  ensures correct_solution(a, b, x, y)
{
  x := tdiv(a + b, 2);
  y := tdiv(a - b, 2);
}
