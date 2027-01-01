//== preamble
ghost predicate is_correct_result(n: int, k: int, result: int)
  requires k > 0
{
  (result > n && tmod(result, k) == 0) && (forall x: int :: n < x && x < result ==> tmod(x, k) != 0)
}
//== signature
method solve(n: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires k > 0
  requires k <= 1000000
  requires in_i64((tdiv(n, k) + 1) * k)
  ensures is_correct_result(n, k, result)
//== solution
lemma tmod_is_mod(x: int, k: int)
  requires x >= 0 && k >= 1
  ensures tmod(x, k) == x % k
{
  assert x == k * (x / k) + x % k;
}

lemma mul_le(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
  assert (b - a) * c >= 0;
}

lemma no_multiple(n: int, k: int, q: int, x: int)
  requires k >= 1 && q * k <= n && n < x && x < (q + 1) * k
  ensures x % k != 0
{
  if x % k == 0 {
    var m := x / k;
    assert x == k * m + x % k;
    assert x == m * k;
    if m <= q {
      mul_le(m, q, k);
      assert false;
    }
    mul_le(q + 1, m, k);
    assert false;
  }
}

lemma div_facts(n: int, k: int)
  requires n >= 0 && k >= 1
  ensures (n / k) * k <= n && n < (n / k + 1) * k
  ensures ((n / k + 1) * k) % k == 0
{
  var q := n / k;
  assert n == k * q + n % k;
  assert (q + 1) * k == q * k + k;
  var r := (q + 1) * k;
  assert r == k * (r / k) + r % k;
  if r % k != 0 {
    var m := r / k;
    assert k * m + r % k == k * (q + 1);
    if m <= q {
      mul_le(m, q, k);
    } else {
      mul_le(q + 1, m, k);
    }
    assert false;
  }
}

method solve(n: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires k > 0
  requires k <= 1000000
  requires in_i64((tdiv(n, k) + 1) * k)
  ensures is_correct_result(n, k, result)
{
  var q := n / k;
  assert q == tdiv(n, k);
  div_facts(n, k);
  var r := (q + 1) * k;
  tmod_is_mod(r, k);
  forall x: int | n < x && x < r
    ensures tmod(x, k) != 0
  {
    no_multiple(n, k, q, x);
    tmod_is_mod(x, k);
  }
  result := r;
}
