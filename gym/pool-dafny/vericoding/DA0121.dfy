//== preamble
ghost function max_coconuts(x: int, y: int, z: int): int
  requires x >= 0
  requires y >= 0
  requires z > 0
{
  (x + y) / z
}

ghost function min_exchange(x: int, y: int, z: int): int
  requires x >= 0
  requires y >= 0
  requires z > 0
{
  if x % z + y % z < z
  then 0
  else z - (if x % z > y % z then x % z else y % z)
}
//== signature
method solve(x: i64, y: i64, z: i64) returns (coconuts: i64, exchange: i64)
  requires x >= 0
  requires y >= 0
  requires z > 0
  requires in_i64(x + y)
  ensures coconuts == max_coconuts(x, y, z)
  ensures exchange == min_exchange(x, y, z)
  ensures coconuts >= x / z + y / z
  ensures coconuts <= x / z + y / z + 1
  ensures exchange >= 0
  ensures exchange < z
//== solution
lemma div_unique(a: int, z: int, q: int, r: int)
  requires z > 0
  requires a >= 0
  requires 0 <= r < z
  requires a == z * q + r
  ensures a / z == q
{
  var d := q - a / z;
  assert a == z * (a / z) + a % z;
  assert 0 <= a % z < z;
  assert z * d == a % z - r;
  if d >= 1 {
    assert z * d >= z;
  }
  if d <= -1 {
    assert z * d <= -z;
  }
}

lemma div_mod_sum(x: int, y: int, z: int)
  requires x >= 0
  requires y >= 0
  requires z > 0
  ensures (x + y) / z == x / z + y / z + (if x % z + y % z >= z then 1 else 0)
{
  assert x == z * (x / z) + x % z;
  assert y == z * (y / z) + y % z;
  assert 0 <= x % z < z;
  assert 0 <= y % z < z;
  if x % z + y % z < z {
    assert x + y == z * (x / z + y / z) + (x % z + y % z);
    div_unique(x + y, z, x / z + y / z, x % z + y % z);
  } else {
    assert x + y == z * (x / z + y / z + 1) + (x % z + y % z - z);
    div_unique(x + y, z, x / z + y / z + 1, x % z + y % z - z);
  }
}

method solve(x: i64, y: i64, z: i64) returns (coconuts: i64, exchange: i64)
  requires x >= 0
  requires y >= 0
  requires z > 0
  requires in_i64(x + y)
  ensures coconuts == max_coconuts(x, y, z)
  ensures exchange == min_exchange(x, y, z)
  ensures coconuts >= x / z + y / z
  ensures coconuts <= x / z + y / z + 1
  ensures exchange >= 0
  ensures exchange < z
{
  div_mod_sum(x, y, z);
  var rx := x % z;
  var ry := y % z;
  var c := (x + y) / z;
  if rx < z - ry {
    return c, 0;
  } else if rx > ry {
    return c, z - rx;
  } else {
    return c, z - ry;
  }
}
