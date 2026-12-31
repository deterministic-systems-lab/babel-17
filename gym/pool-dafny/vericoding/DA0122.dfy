//== preamble
ghost function count_valid_minutes(a: int, b: int): int
  requires a >= 0 && b >= 0
  decreases a + b
{
  if a <= 0 || b <= 0
  then 0
  else if a == 1 && b == 1
  then 0
  else (if a > 1 || b > 1 then 1 else 0)
       + count_valid_minutes(if a < b then a + 1 else a - 2, if a < b then b - 2 else b + 1)
}
//== signature
method solve(a1: i64, a2: i64) returns (result: i64)
  requires a1 >= 1
  requires a1 <= 500
  requires a2 >= 1
  requires a2 <= 500
  ensures result >= 0
  ensures result == count_valid_minutes(a1, a2)
  ensures a1 == 1 && a2 == 1 ==> result == 0
//== solution
method solve(a1: i64, a2: i64) returns (result: i64)
  requires a1 >= 1
  requires a1 <= 500
  requires a2 >= 1
  requires a2 <= 500
  ensures result >= 0
  ensures result == count_valid_minutes(a1, a2)
  ensures a1 == 1 && a2 == 1 ==> result == 0
{
  var x := a1;
  var y := a2;
  var count := 0;
  while (x > 0 && y > 0) && !(x == 1 && y == 1)
    invariant x >= 0 && y >= 0
    invariant count + (x + y) == a1 + a2
    invariant count >= 0
    invariant count + count_valid_minutes(x, y) == count_valid_minutes(a1, a2)
    decreases x + y
  {
    count := count + 1;
    if x < y {
      x, y := x + 1, y - 2;
    } else {
      x, y := x - 2, y + 1;
    }
  }
  return count;
}
