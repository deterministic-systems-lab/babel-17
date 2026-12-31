//== preamble
ghost function takahashi_count(a: int, b: int): int
  requires ((1 <= a) && (a <= 12)) && ((1 <= b) && (b <= 31))
{
  if a > b then a - 1 else a
}
//== signature
method solve(a: i64, b: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 12
  requires 1 <= b
  requires b <= 31
  ensures result == takahashi_count(a, b)
  ensures a > b ==> result == a - 1
  ensures a <= b ==> result == a
//== solution
method solve(a: i64, b: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 12
  requires 1 <= b
  requires b <= 31
  ensures result == takahashi_count(a, b)
  ensures a > b ==> result == a - 1
  ensures a <= b ==> result == a
{
  result := if a > b then a - 1 else a;
}
