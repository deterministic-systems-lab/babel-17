//== preamble
ghost predicate is_power_of_two(n: int)
  decreases n
{
  if n <= 0 then false else if n == 1 then true else if n % 2 == 1 then false else is_power_of_two(n / 2)
}

ghost predicate correct_result(n: int, result: int)
{
  if tmod(n, 2) == 1 then result == (n - 1) / 2
  else exists z: int :: (((1 <= z && z <= n) && is_power_of_two(z)) && z <= n) && (z * 2 > n && result == (n - z) / 2)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 600000
  ensures correct_result(n, result)
//== solution
lemma double(z: int)
  requires z >= 1
  requires is_power_of_two(z)
  ensures is_power_of_two(2 * z)
{
  assert (2 * z) % 2 == 0;
  assert (2 * z) / 2 == z;
}

method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 600000
  ensures correct_result(n, result)
{
  assert tmod(n, 2) == n % 2;
  if n % 2 == 1 {
    return (n - 1) / 2;
  }
  var z := 1;
  while z <= n / 2
    invariant 1 <= z <= n
    invariant is_power_of_two(z)
    decreases n - z
  {
    double(z);
    z := z * 2;
  }
  result := (n - z) / 2;
  assert (((1 <= z && z <= n) && is_power_of_two(z)) && z <= n) && (z * 2 > n && result == (n - z) / 2);
}
