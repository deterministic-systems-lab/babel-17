//== preamble
ghost function calculate_deposit(initial: int, years: int): int
  requires initial >= 0
  requires years >= 0
  decreases years
{
  if years == 0 then
    initial
  else
    // the port's two calls to calculate_deposit(initial, years - 1), bound once, so the compiled copy isn't exponential
    var prev := calculate_deposit(initial, years - 1);
    prev + prev / 100
}
//== signature
method solve(x: i64) returns (years: i64)
  requires x >= 101
  requires x <= 1000000
  ensures years >= 0
  ensures calculate_deposit(100, years) >= x
  ensures years == 0 || calculate_deposit(100, years - 1) < x
//== solution
method solve(x: i64) returns (years: i64)
  requires x >= 101
  requires x <= 1000000
  ensures years >= 0
  ensures calculate_deposit(100, years) >= x
  ensures years == 0 || calculate_deposit(100, years - 1) < x
{
  var y := 0;
  var cur := 100;
  while cur < x
    invariant 0 <= y <= cur - 100
    invariant cur == calculate_deposit(100, y)
    invariant cur >= 100
    invariant y == 0 || calculate_deposit(100, y - 1) < x
    decreases x - cur
  {
    cur := cur + cur / 100;
    y := y + 1;
  }
  years := y;
}
