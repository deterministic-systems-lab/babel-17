//== preamble
ghost function triangular_number(n: int): int
  requires n >= 0
{
  (n * (n + 1)) / 2
}

ghost predicate is_minimal_time(t: int, x: int)
  requires x >= 1
{
  ((t >= 1) && (triangular_number(t) >= x)) && ((t == 1) || (triangular_number(t - 1) < x))
}
//== signature
method solve(x: i64) returns (result: i64)
  requires x >= 1
  requires x <= 1000000000
  ensures is_minimal_time(result, x)
//== solution
lemma tri_step(t: int)
  requires t >= 1
  ensures triangular_number(t) == triangular_number(t - 1) + t
{
  assert t * (t + 1) == (t - 1) * t + 2 * t;
}

method solve(x: i64) returns (result: i64)
  requires x >= 1
  requires x <= 1000000000
  ensures is_minimal_time(result, x)
{
  var t := 1;
  var s := 1;
  assert s == triangular_number(t);
  while s < x
    invariant 1 <= t <= s <= 2 * x
    invariant s == triangular_number(t)
    invariant t == 1 || triangular_number(t - 1) < x
    decreases x - s
  {
    t := t + 1;
    s := s + t;
    tri_step(t);
  }
  result := t;
}
