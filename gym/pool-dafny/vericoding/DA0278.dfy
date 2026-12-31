//== preamble
ghost predicate valid_input(n: int)
{
  1 <= n && n <= 100
}

ghost predicate valid_output(result: int)
{
  result >= 0
}

ghost predicate is_prime(p: int)
{
  p >= 2 && (forall c: int :: 2 <= c && c < p ==> p % c != 0)
}

ghost function mult(j: int, p: int): int
  requires j >= 1
  requires p >= 2
  decreases j
{
  if j % p == 0 then 1 + mult(j / p, p) else 0
}

ghost function fact_exp(n: int, p: int): int
  requires n >= 0
  requires p >= 2
  decreases n
{
  if n == 0 then 0 else fact_exp(n - 1, p) + mult(n, p)
}

ghost function max_exp(n: int, p: int): int
  requires n >= 0
  requires p >= 2
{
  if is_prime(p) then fact_exp(n, p) else 0
}

ghost function ways(n: int, p: int, t: int): int
  requires 0 <= n && (2 <= p && p <= n + 1)
  decreases n + 1 - p
{
  if p > n
  then (if t == 1 then 1 else 0)
  else (if tmod(t, 1) == 0 && 0 <= max_exp(n, p) then ways(n, p + 1, tdiv(t, 1)) else 0)
       + ((if tmod(t, 3) == 0 && 2 <= max_exp(n, p) then ways(n, p + 1, tdiv(t, 3)) else 0)
       + ((if tmod(t, 5) == 0 && 4 <= max_exp(n, p) then ways(n, p + 1, tdiv(t, 5)) else 0)
       + ((if tmod(t, 15) == 0 && 14 <= max_exp(n, p) then ways(n, p + 1, tdiv(t, 15)) else 0)
       + ((if tmod(t, 25) == 0 && 24 <= max_exp(n, p) then ways(n, p + 1, tdiv(t, 25)) else 0)
       + (if tmod(t, 75) == 0 && 74 <= max_exp(n, p) then ways(n, p + 1, tdiv(t, 75)) else 0)))))
}

ghost function count_divisors_with_75_factors(n: int): int
  requires valid_input(n)
{
  ways(n, 2, 75)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires valid_input(n)
  ensures valid_output(result)
  ensures result == count_divisors_with_75_factors(n)
//== solution
lemma div_step(x: int, p: int)
  requires x >= 1
  requires p >= 2
  requires x % p == 0
  ensures x / p >= 1
  ensures x / p < x
{
  var q := x / p;
  assert x == p * q;
  assert q >= 1;
  assert p * q >= 2 * q;
}

// The port's second spec, max_exp_of, as a helper.
method max_exp_of(n: int, p: int) returns (e: int)
  requires 1 <= n && n <= 100
  requires 2 <= p && p <= n
  ensures e == max_exp(n, p)
  ensures e >= 0
{
  var d := 2;
  while d < p
    invariant 2 <= d <= p
    invariant forall c: int :: 2 <= c < d ==> p % c != 0
  {
    if p % d == 0 {
      assert !is_prime(p);
      return 0;
    }
    d := d + 1;
  }
  assert is_prime(p);
  e := 0;
  var j := 1;
  while j <= n
    invariant 1 <= j <= n + 1
    invariant e == fact_exp(j - 1, p)
    invariant 0 <= e
  {
    var x := j;
    var m := 0;
    while x % p == 0
      invariant x >= 1
      invariant m + mult(x, p) == mult(j, p)
      invariant 0 <= m
      decreases x
    {
      div_step(x, p);
      x := x / p;
      m := m + 1;
    }
    e := e + m;
    j := j + 1;
  }
}

lemma unfold_1(n: int, p: int, e: int)
  requires 1 <= n <= 100 && 2 <= p <= n && e == max_exp(n, p) && e >= 0
  ensures ways(n, p, 1) == ways(n, p + 1, 1)
{
}

lemma unfold_3(n: int, p: int, e: int)
  requires 1 <= n <= 100 && 2 <= p <= n && e == max_exp(n, p) && e >= 0
  ensures ways(n, p, 3) == ways(n, p + 1, 3) + (if e >= 2 then ways(n, p + 1, 1) else 0)
{
}

lemma unfold_5(n: int, p: int, e: int)
  requires 1 <= n <= 100 && 2 <= p <= n && e == max_exp(n, p) && e >= 0
  ensures ways(n, p, 5) == ways(n, p + 1, 5) + (if e >= 4 then ways(n, p + 1, 1) else 0)
{
}

lemma unfold_15(n: int, p: int, e: int)
  requires 1 <= n <= 100 && 2 <= p <= n && e == max_exp(n, p) && e >= 0
  ensures ways(n, p, 15) == ways(n, p + 1, 15) + (if e >= 2 then ways(n, p + 1, 5) else 0)
                            + (if e >= 4 then ways(n, p + 1, 3) else 0) + (if e >= 14 then ways(n, p + 1, 1) else 0)
{
}

lemma unfold_25(n: int, p: int, e: int)
  requires 1 <= n <= 100 && 2 <= p <= n && e == max_exp(n, p) && e >= 0
  ensures ways(n, p, 25) == ways(n, p + 1, 25) + (if e >= 4 then ways(n, p + 1, 5) else 0)
                            + (if e >= 24 then ways(n, p + 1, 1) else 0)
{
}

lemma unfold_75(n: int, p: int, e: int)
  requires 1 <= n <= 100 && 2 <= p <= n && e == max_exp(n, p) && e >= 0
  ensures ways(n, p, 75) == ways(n, p + 1, 75) + (if e >= 2 then ways(n, p + 1, 25) else 0)
                            + (if e >= 4 then ways(n, p + 1, 15) else 0) + (if e >= 14 then ways(n, p + 1, 5) else 0)
                            + (if e >= 24 then ways(n, p + 1, 3) else 0) + (if e >= 74 then ways(n, p + 1, 1) else 0)
{
}

// The port's solve loop, apart, its assertions verified one at a time: together they time out.
method {:isolate_assertions} count_ways(n: int) returns (w75: int)
  requires 1 <= n <= 100
  ensures w75 == ways(n, 2, 75)
  ensures 0 <= w75 <= 40000 * 99
{
  var w1, w3, w5, w15, w25 := 1, 0, 0, 0, 0;
  w75 := 0;
  var p := n;
  assert ways(n, n + 1, 1) == 1;
  assert ways(n, n + 1, 3) == 0;
  assert ways(n, n + 1, 5) == 0;
  assert ways(n, n + 1, 15) == 0;
  assert ways(n, n + 1, 25) == 0;
  assert ways(n, n + 1, 75) == 0;
  while p >= 2
    invariant 1 <= p <= n
    invariant w1 == ways(n, p + 1, 1)
    invariant w3 == ways(n, p + 1, 3)
    invariant w5 == ways(n, p + 1, 5)
    invariant w15 == ways(n, p + 1, 15)
    invariant w25 == ways(n, p + 1, 25)
    invariant w75 == ways(n, p + 1, 75)
    invariant 0 <= w1 <= 1
    invariant 0 <= w3 <= n - p
    invariant 0 <= w5 <= n - p
    invariant 0 <= w15 <= 200 * (n - p)
    invariant 0 <= w25 <= 200 * (n - p)
    invariant 0 <= w75 <= 40000 * (n - p)
    decreases p
  {
    var e := max_exp_of(n, p);
    unfold_1(n, p, e);
    unfold_3(n, p, e);
    unfold_5(n, p, e);
    unfold_15(n, p, e);
    unfold_25(n, p, e);
    unfold_75(n, p, e);
    var a3 := w3 + (if e >= 2 then w1 else 0);
    var a5 := w5 + (if e >= 4 then w1 else 0);
    var a15 := w15 + (if e >= 2 then w5 else 0) + (if e >= 4 then w3 else 0) + (if e >= 14 then w1 else 0);
    var a25 := w25 + (if e >= 4 then w5 else 0) + (if e >= 24 then w1 else 0);
    var a75 := w75 + (if e >= 2 then w25 else 0) + (if e >= 4 then w15 else 0) + (if e >= 14 then w5 else 0)
               + (if e >= 24 then w3 else 0) + (if e >= 74 then w1 else 0);
    w3, w5, w15, w25, w75 := a3, a5, a15, a25, a75;
    p := p - 1;
  }
}

method solve(n: i64) returns (result: i64)
  requires valid_input(n)
  ensures valid_output(result)
  ensures result == count_divisors_with_75_factors(n)
{
  result := count_ways(n);
}
