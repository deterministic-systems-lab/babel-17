//== preamble
ghost function candies_used(x: int, d: int, k: int): int
{
  x * ((d - 1) * k + 1)
}

ghost predicate valid_distribution(x: int, d: int, n: int, k: int, big_m: int, big_d: int)
{
  (1 <= x && x <= big_m) && ((1 <= d && d <= big_d) && candies_used(x, d, k) <= n)
}

ghost function person1_candies(x: int, d: int): int
{
  x * d
}
//== signature
method solve(n: i64, k: i64, big_m: i64, big_d: i64) returns (result: i64)
  requires 2 <= n
  requires n <= 500
  requires 2 <= k
  requires k <= n
  requires 1 <= big_m
  requires big_m <= n
  requires 1 <= big_d
  requires big_d <= n
  requires big_m * big_d * k >= n
  ensures result >= 0
  ensures result <= big_m * big_d
  ensures forall x: int, d: int :: ((1 <= x && x <= big_m) && (1 <= d && d <= big_d)) && valid_distribution(x, d, n, k, big_m, big_d) ==> person1_candies(x, d) <= result
  ensures exists x: int, d: int :: ((1 <= x && x <= big_m) && (1 <= d && d <= big_d)) && valid_distribution(x, d, n, k, big_m, big_d) && person1_candies(x, d) == result
//== solution
lemma mul_le(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
  assert (b - a) * c >= 0;
}

lemma div_le(x: int, n: int, c: int)
  requires c >= 1 && n >= 0 && x * c <= n
  ensures x <= n / c
{
  assert n == (n / c) * c + n % c;
  assert n % c < c;
  if x > n / c {
    mul_le(n / c + 1, x, c);
    assert (n / c + 1) * c == (n / c) * c + c;
  }
}

lemma le_div(x: int, n: int, c: int)
  requires c >= 1 && n >= 0 && x <= n / c
  ensures x * c <= n
{
  mul_le(x, n / c, c);
  assert n == (n / c) * c + n % c;
  assert n % c >= 0;
}

method solve(n: i64, k: i64, big_m: i64, big_d: i64) returns (result: i64)
  requires 2 <= n
  requires n <= 500
  requires 2 <= k
  requires k <= n
  requires 1 <= big_m
  requires big_m <= n
  requires 1 <= big_d
  requires big_d <= n
  requires big_m * big_d * k >= n
  ensures result >= 0
  ensures result <= big_m * big_d
  ensures forall x: int, d: int :: ((1 <= x && x <= big_m) && (1 <= d && d <= big_d)) && valid_distribution(x, d, n, k, big_m, big_d) ==> person1_candies(x, d) <= result
  ensures exists x: int, d: int :: ((1 <= x && x <= big_m) && (1 <= d && d <= big_d)) && valid_distribution(x, d, n, k, big_m, big_d) && person1_candies(x, d) == result
{
  var best: int := 1;
  ghost var bx: int := 1;
  ghost var bd: int := 1;
  assert candies_used(1, 1, k) == 1;
  var d: int := 1;
  while d <= big_d
    invariant 1 <= d <= big_d + 1
    invariant valid_distribution(bx, bd, n, k, big_m, big_d)
    invariant best == bx * bd
    invariant forall xi: int, di: int :: 1 <= di < d && valid_distribution(xi, di, n, k, big_m, big_d) ==> person1_candies(xi, di) <= best
    decreases big_d + 1 - d
  {
    mul_le(0, d - 1, k);
    var c: int := (d - 1) * k + 1;
    var q: int := n / c;
    var x: int := if big_m < q then big_m else q;
    if x * d > best {
      le_div(x, n, c);
      if x < 1 {
        mul_le(x, 0, d);
      }
      assert candies_used(x, d, k) == x * c;
      best := x * d;
      bx, bd := x, d;
    }
    forall xi: int | valid_distribution(xi, d, n, k, big_m, big_d)
      ensures person1_candies(xi, d) <= best
    {
      assert candies_used(xi, d, k) == xi * c;
      div_le(xi, n, c);
      mul_le(xi, x, d);
    }
    d := d + 1;
  }
  mul_le(bx, big_m, bd);
  mul_le(bd, big_d, big_m);
  mul_le(big_m, 500, big_d);
  assert big_m * bd == bd * big_m;
  assert big_m * big_d == big_d * big_m;
  result := best;
}
