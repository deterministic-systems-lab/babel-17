//== preamble
ghost function compute_position(days: int, v0: int, v1: int, a: int, l: int): int
  requires days >= 0
  requires (v0 >= 0 && v1 >= v0) && (a >= 0 && l >= 0)
  decreases days
{
  if days == 0 then
    0
  else
    // the port's two calls to compute_position(days - 1, ...), bound once, so the compiled copy isn't exponential
    var prev := compute_position(days - 1, v0, v1, a, l);
    (if prev - l > 0 then prev - l else 0)
    + (if v1 < v0 + a * (days - 1) then v1 else v0 + a * (days - 1))
}
//== signature
method solve(c: i64, v0: i64, v1: i64, a: i64, l: i64) returns (result: i64)
  requires 1 <= c <= 1000
  requires c <= 999
  requires (0 <= l < v0) && (v0 <= v1 <= 1000)
  requires 0 <= a <= 1000
  ensures result >= 1
  ensures compute_position(result, v0, v1, a, l) >= c
  ensures forall days: int :: 1 <= days < result ==> compute_position(days, v0, v1, a, l) < c
//== solution
method solve(c: i64, v0: i64, v1: i64, a: i64, l: i64) returns (result: i64)
  requires 1 <= c <= 1000
  requires c <= 999
  requires (0 <= l < v0) && (v0 <= v1 <= 1000)
  requires 0 <= a <= 1000
  ensures result >= 1
  ensures compute_position(result, v0, v1, a, l) >= c
  ensures forall days: int :: 1 <= days < result ==> compute_position(days, v0, v1, a, l) < c
{
  var pos := 0;
  var day := 0;
  while pos < c
    invariant 0 <= day <= pos
    invariant pos <= 2000
    invariant pos == compute_position(day, v0, v1, a, l)
    invariant forall d: int :: 1 <= d < day ==> compute_position(d, v0, v1, a, l) < c
    invariant day > 0 || pos == 0
    decreases c - pos
  {
    var back := if pos - l > 0 then pos - l else 0;
    var read := if v1 < v0 + a * day then v1 else v0 + a * day;
    assert compute_position(day + 1, v0, v1, a, l) == back + read;
    pos := back + read;
    day := day + 1;
  }
  result := day;
}
