//== preamble
ghost predicate valid_input(a: int, b: int)
{
  ((a >= 1 && a <= 1000) && (b >= 1 && b <= 1000)) && a != b
}

ghost function abs(x: int): int
{
  if x >= 0 then x else -x
}

ghost function tiredness_for_steps(n: int): int
  requires n >= 0
{
  n * (n + 1) / 2
}

ghost function optimal_meeting_point(a: int, b: int): int
{
  tdiv(a + b, 2)
}

ghost function minimum_total_tiredness(a: int, b: int): int
  requires valid_input(a, b)
{
  tiredness_for_steps(abs(optimal_meeting_point(a, b) - a))
  + tiredness_for_steps(abs(b - optimal_meeting_point(a, b)))
}
//== signature
method solve(a: i64, b: i64) returns (result: i64)
  requires a >= 1
  requires a <= 1000
  requires b >= 1
  requires b <= 1000
  requires a != b
  ensures result >= 0
  ensures result == minimum_total_tiredness(a, b)
//== solution
lemma steps_bound(d: int)
  requires 0 <= d <= 1000
  ensures 0 <= d * (d + 1) <= 1001000
{
  assert d * (d + 1) <= 1000 * (d + 1);
  assert 1000 * (d + 1) <= 1001000;
}

method solve(a: i64, b: i64) returns (result: i64)
  requires a >= 1
  requires a <= 1000
  requires b >= 1
  requires b <= 1000
  requires a != b
  ensures result >= 0
  ensures result == minimum_total_tiredness(a, b)
{
  var c := (a + b) / 2;
  assert c == optimal_meeting_point(a, b);
  var da := if c - a >= 0 then c - a else a - c;
  var db := if b - c >= 0 then b - c else c - b;
  assert da == abs(c - a) && db == abs(b - c);
  steps_bound(da);
  steps_bound(db);
  result := da * (da + 1) / 2 + db * (db + 1) / 2;
}
