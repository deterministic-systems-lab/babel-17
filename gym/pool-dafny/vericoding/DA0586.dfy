//== preamble
ghost predicate valid_input(x: int, y: int, z: int)
{
  ((x >= 1 && y >= 1) && z >= 1) && y + 2 * z <= x
}

ghost function max_people(x: int, y: int, z: int): int
  requires valid_input(x, y, z)
{
  (x - z) / (y + z)
}

ghost predicate valid_solution(x: int, y: int, z: int, result: int)
  requires valid_input(x, y, z)
{
  (result == max_people(x, y, z) && result >= 0)
  && (result * (y + z) <= x - z && x - z < (result + 1) * (y + z))
}
//== signature
method solve(x: i64, y: i64, z: i64) returns (result: i64)
  requires x >= 1
  requires y >= 1
  requires z >= 1
  requires y + 2 * z <= x
  ensures valid_solution(x, y, z, result)
//== solution
lemma div_bounds(p: int, d: int)
  requires p >= 0 && d >= 1
  ensures 0 <= p / d <= p
  ensures (p / d) * d <= p < (p / d + 1) * d
{
  assert p == d * (p / d) + p % d;
  assert (p / d + 1) * d == (p / d) * d + d;
  if p / d < 0 {
    assert d * (p / d) < 0;
  }
  if p / d > p {
    assert d * (p / d) >= p / d;
  }
}

method solve(x: i64, y: i64, z: i64) returns (result: i64)
  requires x >= 1
  requires y >= 1
  requires z >= 1
  requires y + 2 * z <= x
  ensures valid_solution(x, y, z, result)
{
  div_bounds(x - z, y + z);
  result := (x - z) / (y + z);
}
