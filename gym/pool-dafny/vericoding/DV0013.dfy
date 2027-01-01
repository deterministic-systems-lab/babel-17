//== preamble
ghost function power(base: int, exp: int): int
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * power(base, exp - 1)
}
//== signature
method if_power_of_four(n: i64) returns (result: bool)
  requires n >= 0
  ensures result == (exists m: int :: (0 <= m && m < 32) && n == power(4, m))
//== solution
method if_power_of_four(n: i64) returns (result: bool)
  requires n >= 0
  ensures result == (exists m: int :: (0 <= m && m < 32) && n == power(4, m))
{
  var k := 0;
  var q := 1;
  while k < 32
    invariant 0 <= k <= 32
    invariant q == power(4, k)
    invariant forall j: int :: 0 <= j < k ==> n != power(4, j)
  {
    if q == n {
      return true;
    }
    q := q * 4;
    k := k + 1;
  }
  return false;
}
