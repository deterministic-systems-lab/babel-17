//== preamble
ghost function max(a: int, b: int): int
{
  if a >= b then a else b
}

ghost predicate valid_input(a: int, b: int, c: int)
{
  ((1 <= a && a <= 100) && (1 <= b && b <= 100)) && (1 <= c && c <= 100)
}

ghost predicate is_triangle(a: int, b: int, c: int)
{
  (a + b > c && a + c > b) && b + c > a
}

ghost function min_operations_needed(a: int, b: int, c: int): int
  requires valid_input(a, b, c)
{
  max(0, (max(max(a, b), c) - ((a + b + c) - max(max(a, b), c))) + 1)
}
//== signature
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 100
  requires 1 <= b
  requires b <= 100
  requires 1 <= c
  requires c <= 100
  ensures result >= 0
  ensures result == min_operations_needed(a, b, c)
  ensures (result == 0) == is_triangle(a, b, c)
//== solution
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 100
  requires 1 <= b
  requires b <= 100
  requires 1 <= c
  requires c <= 100
  ensures result >= 0
  ensures result == min_operations_needed(a, b, c)
  ensures (result == 0) == is_triangle(a, b, c)
{
  var mx := if a >= b then (if a >= c then a else c) else (if b >= c then b else c);
  var s := a + b + c - mx;
  assert mx == max(max(a, b), c);
  if mx < s {
    result := 0;
  } else {
    result := mx - s + 1;
  }
}
