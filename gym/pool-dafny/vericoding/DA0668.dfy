//== preamble
ghost function min_of_three(x: int, y: int, z: int): int
{
  if x <= y && x <= z then x else if y <= z then y else z
}

ghost function correct_result(a: int, b: int, c: int): int
{
  min_of_three(a + b, a + c, b + c)
}
//== signature
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 10000
  requires 1 <= b
  requires b <= 10000
  requires 1 <= c
  requires c <= 10000
  ensures result == correct_result(a, b, c)
//== solution
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 10000
  requires 1 <= b
  requires b <= 10000
  requires 1 <= c
  requires c <= 10000
  ensures result == correct_result(a, b, c)
{
  var sum1 := a + b;
  var sum2 := a + c;
  var sum3 := b + c;
  if sum1 <= sum2 && sum1 <= sum3 {
    result := sum1;
  } else if sum2 <= sum3 {
    result := sum2;
  } else {
    result := sum3;
  }
}
