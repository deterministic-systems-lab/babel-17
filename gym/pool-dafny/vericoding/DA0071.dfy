//== preamble
ghost function pow(base: int, exp: int): int
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * pow(base, exp - 1)
}
//== signature
method solve(a: i64, b: i64) returns (years: i64)
  requires 1 <= a
  requires a <= b
  requires b <= 10
  ensures years >= 0
  ensures a * pow(3, years) > b * pow(2, years)
  ensures years == 0 || a * pow(3, years - 1) <= b * pow(2, years - 1)
//== solution
lemma pow_six()
  ensures pow(3, 6) == 729
  ensures pow(2, 6) == 64
{
  assert pow(3, 0) == 1;
  assert pow(3, 1) == 3;
  assert pow(3, 2) == 9;
  assert pow(3, 3) == 27;
  assert pow(3, 4) == 81;
  assert pow(3, 5) == 243;
  assert pow(3, 6) == 729;
  assert pow(2, 0) == 1;
  assert pow(2, 1) == 2;
  assert pow(2, 2) == 4;
  assert pow(2, 3) == 8;
  assert pow(2, 4) == 16;
  assert pow(2, 5) == 32;
  assert pow(2, 6) == 64;
}

method solve(a: i64, b: i64) returns (years: i64)
  requires 1 <= a
  requires a <= b
  requires b <= 10
  ensures years >= 0
  ensures a * pow(3, years) > b * pow(2, years)
  ensures years == 0 || a * pow(3, years - 1) <= b * pow(2, years - 1)
{
  pow_six();
  var y := 0;
  var p3 := 1;
  var p2 := 1;
  while a * p3 <= b * p2
    invariant 0 <= y <= 6
    invariant p3 == pow(3, y)
    invariant p2 == pow(2, y)
    invariant y == 0 || a * pow(3, y - 1) <= b * pow(2, y - 1)
    decreases 6 - y
  {
    if y == 6 {
      assert a * p3 > b * p2;
    }
    assert pow(3, y + 1) == 3 * pow(3, y);
    assert pow(2, y + 1) == 2 * pow(2, y);
    p3 := 3 * p3;
    p2 := 2 * p2;
    y := y + 1;
  }
  years := y;
}
