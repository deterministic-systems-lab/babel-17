//== preamble
ghost predicate is_prime_number(n: int)
{
  n >= 2 && forall k: int :: (2 <= k && k < n) ==> n % k != 0
}
//== signature
method is_multiply_prime(a: i64) returns (result: bool)
  requires a >= 0 && a < 100
  ensures a < 8 ==> result == false
  ensures (result == true) == exists p1: int, p2: int, p3: int :: (((p1 >= 2 && p1 <= a / 4) && ((p2 >= 2 && p2 <= a / 4) && (p3 >= 2 && p3 <= a / 4))) && ((is_prime_number(p1) && (is_prime_number(p2) && is_prime_number(p3))) && a == p1 * p2 * p3))
//== solution
method check_prime(m: int) returns (res: bool)
  requires m >= 2
  ensures res == is_prime_number(m)
{
  var d := 2;
  while d < m
    invariant 2 <= d <= m
    invariant forall k: int :: (2 <= k && k < d) ==> m % k != 0
  {
    if m % d == 0 {
      return false;
    }
    d := d + 1;
  }
  return true;
}

method is_multiply_prime(a: i64) returns (result: bool)
  requires a >= 0 && a < 100
  ensures a < 8 ==> result == false
  ensures (result == true) == exists p1: int, p2: int, p3: int :: (((p1 >= 2 && p1 <= a / 4) && ((p2 >= 2 && p2 <= a / 4) && (p3 >= 2 && p3 <= a / 4))) && ((is_prime_number(p1) && (is_prime_number(p2) && is_prime_number(p3))) && a == p1 * p2 * p3))
{
  if a < 8 {
    return false;
  }
  var b := a / 4;
  var i := 2;
  while i <= b
    invariant 2 <= i <= b + 1
    invariant forall q1: int, q2: int, q3: int :: (2 <= q1 < i && 2 <= q2 <= b && 2 <= q3 <= b) ==> !((is_prime_number(q1) && is_prime_number(q2) && is_prime_number(q3)) && a == q1 * q2 * q3)
  {
    var j := 2;
    while j <= b
      invariant 2 <= j <= b + 1
      invariant forall q2: int, q3: int :: (2 <= q2 < j && 2 <= q3 <= b) ==> !((is_prime_number(i) && is_prime_number(q2) && is_prime_number(q3)) && a == i * q2 * q3)
    {
      var k := 2;
      while k <= b
        invariant 2 <= k <= b + 1
        invariant forall q3: int :: 2 <= q3 < k ==> !((is_prime_number(i) && is_prime_number(j) && is_prime_number(q3)) && a == i * j * q3)
      {
        if a == i * j * k {
          var pi := check_prime(i);
          var pj := check_prime(j);
          var pk := check_prime(k);
          if pi && pj && pk {
            return true;
          }
        }
        k := k + 1;
      }
      j := j + 1;
    }
    i := i + 1;
  }
  return false;
}
