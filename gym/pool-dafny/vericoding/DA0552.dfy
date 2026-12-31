//== preamble
ghost function count_valid_triples(k: int, s: int): int
  requires k >= 0
{
  count_valid_triples_helper(k, s, 0)
}

ghost function count_valid_triples_helper(k: int, s: int, z: int): int
  requires k >= 0
  requires z >= 0
  decreases if k >= z then (k + 1) - z else 0
{
  if z > k
  then 0
  else count_valid_triples_for_z(k, s, z) + count_valid_triples_helper(k, s, z + 1)
}

ghost function count_valid_triples_for_z(k: int, s: int, z: int): int
  requires k >= 0
  requires z >= 0
{
  count_valid_triples_for_z_helper(k, s, z, 0)
}

ghost function count_valid_triples_for_z_helper(k: int, s: int, z: int, y: int): int
  requires k >= 0
  requires z >= 0
  requires y >= 0
  decreases if k >= y then (k + 1) - y else 0
{
  if y > k
  then 0
  else (if 0 <= (s - y) - z && (s - y) - z <= k then 1 else 0) + count_valid_triples_for_z_helper(k, s, z, y + 1)
}
//== signature
method count_triples(k: i64, s: i64) returns (count: i64)
  requires k >= 0
  requires k <= 350
  requires s >= 0
  requires s <= 3 * k
  ensures count == count_valid_triples(k, s)
  ensures count >= 0
//== solution
method count_triples(k: i64, s: i64) returns (count: i64)
  requires k >= 0
  requires k <= 350
  requires s >= 0
  requires s <= 3 * k
  ensures count == count_valid_triples(k, s)
  ensures count >= 0
{
  var c := 0;
  var z := 0;
  while z <= k
    invariant 0 <= z <= k + 1
    invariant c == count_valid_triples(k, s) - count_valid_triples_helper(k, s, z)
    invariant 0 <= c <= z * 1000
    decreases k + 1 - z
  {
    var zc := 0;
    var y := 0;
    while y <= k
      invariant 0 <= y <= k + 1
      invariant zc == count_valid_triples_for_z(k, s, z) - count_valid_triples_for_z_helper(k, s, z, y)
      invariant 0 <= zc <= y
      decreases k + 1 - y
    {
      var x := s - y - z;
      if 0 <= x && x <= k {
        zc := zc + 1;
      }
      y := y + 1;
    }
    c := c + zc;
    z := z + 1;
  }
  count := c;
}
