//== preamble
ghost function power2(k: int): int
  requires k >= 0
  decreases k
{
  if k == 0 then 1 else 2 * power2(k - 1)
}

ghost predicate valid_query(a: int)
{
  2 <= a && a <= power2(25) - 1
}

ghost predicate valid_queries(queries: seq<int>)
{
  forall i: int :: (0 <= i && i < |queries|) ==> valid_query(queries[i])
}

ghost function largest_proper_divisor(n: int): int
  requires n > 1
{
  largest_proper_divisor_helper(n, 2)
}

ghost function largest_proper_divisor_helper(n: int, d: int): int
  requires n > 1
  requires d >= 2
  decreases n - d
{
  if d * d > n
  then 1
  else if n % d == 0
  then
    if n / d == d
    then n / d
    else
      // the port calls largest_proper_divisor_helper(n, d + 1) twice here; bound once with var,
      // since check 4 compiles this and the port's form takes exponential time there
      var rest := largest_proper_divisor_helper(n, d + 1);
      if n / d > rest then n / d else rest
  else largest_proper_divisor_helper(n, d + 1)
}

ghost predicate valid_results(queries: seq<int>, results: seq<int>)
{
  |results| == |queries|
  && (forall i: int :: (0 <= i && i < |results|) ==> (results[i] >= 1 && (forall j: int :: (0 <= j && j < |queries|) ==> (exists c: int :: (((((1 <= c && c <= 26) && power2(c) - 1 >= queries[j]) && (c == 1 || power2(c - 1) - 1 < queries[j])) && (power2(c) - 1 > queries[j] ==> results[j] == power2(c) - 1)) && (power2(c) - 1 == queries[j] ==> results[j] == (if power2(c) - 1 <= 1 then 1 else largest_proper_divisor(power2(c) - 1))))))))
}
//== signature
method solve(queries: vec<i64>) returns (results: vec<i64>)
  requires valid_queries(queries)
  ensures valid_results(queries, results)
//== solution
ghost predicate answer_ok(q: int, r: int)
{
  exists c: int :: (((((1 <= c && c <= 26) && power2(c) - 1 >= q) && (c == 1 || power2(c - 1) - 1 < q)) && (power2(c) - 1 > q ==> r == power2(c) - 1)) && (power2(c) - 1 == q ==> r == (if power2(c) - 1 <= 1 then 1 else largest_proper_divisor(power2(c) - 1))))
}

lemma p25()
  ensures power2(25) == 33554432
{
  assert power2(0) == 1;
  assert power2(1) == 2;
  assert power2(2) == 4;
  assert power2(3) == 8;
  assert power2(4) == 16;
  assert power2(5) == 32;
  assert power2(6) == 64;
  assert power2(7) == 128;
  assert power2(8) == 256;
  assert power2(9) == 512;
  assert power2(10) == 1024;
  assert power2(11) == 2048;
  assert power2(12) == 4096;
  assert power2(13) == 8192;
  assert power2(14) == 16384;
  assert power2(15) == 32768;
  assert power2(16) == 65536;
  assert power2(17) == 131072;
  assert power2(18) == 262144;
  assert power2(19) == 524288;
  assert power2(20) == 1048576;
  assert power2(21) == 2097152;
  assert power2(22) == 4194304;
  assert power2(23) == 8388608;
  assert power2(24) == 16777216;
}

lemma mul_le(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures c * a <= c * b
{
  assert c * (b - a) >= 0;
}

lemma div_exact(n: int, e: int)
  requires n > 1 && e >= 2 && n % e == 0
  ensures n == e * (n / e)
  ensures n / e >= 1
{
  var q := n / e;
  assert n == e * q + n % e;
  if q <= 0 {
    mul_le(q, 0, e);
  }
}

lemma helper_bound(n: int, e: int)
  requires n > 1 && e >= 2
  ensures largest_proper_divisor_helper(n, e) >= 1
  ensures largest_proper_divisor_helper(n, e) == 1 || largest_proper_divisor_helper(n, e) * e <= n
  decreases n - e
{
  var v := largest_proper_divisor_helper(n, e);
  if e * e <= n {
    mul_le(2, e, e);
    helper_bound(n, e + 1);
    var h := largest_proper_divisor_helper(n, e + 1);
    mul_le(e, e + 1, h);
    assert h == 1 || h * e <= n;
    if n % e == 0 {
      div_exact(n, e);
      var q := n / e;
      if v == q {
        assert v * e == e * q;
      } else {
        assert v == h;
      }
    } else {
      assert v == h;
    }
  } else {
    assert v == 1;
  }
}

lemma lpd_at(n: int, d: int)
  requires n > 1 && d >= 2 && d * d <= n && n % d == 0
  ensures largest_proper_divisor_helper(n, d) == n / d
{
  var q := n / d;
  div_exact(n, d);
  assert n == d * q;
  if q < d {
    mul_le(q + 1, d, d);
    assert d * (q + 1) == d * q + d;
    assert false;
  }
  helper_bound(n, d + 1);
  var h := largest_proper_divisor_helper(n, d + 1);
  if h >= q {
    assert h != 1;
    assert h * (d + 1) <= n;
    mul_le(q, h, d + 1);
    assert (d + 1) * q == d * q + q;
    assert (d + 1) * h == h * (d + 1);
    assert false;
  }
}

method lpd(n: i64) returns (r: i64)
  requires n > 1 && n <= 33554431
  ensures r == largest_proper_divisor(n)
  ensures r >= 1
{
  var d: int := 2;
  while d * d <= n && n % d != 0
    invariant 2 <= d <= n
    invariant largest_proper_divisor_helper(n, 2) == largest_proper_divisor_helper(n, d)
    decreases n - d
  {
    mul_le(2, d, d);
    d := d + 1;
  }
  if d * d > n {
    return 1;
  }
  lpd_at(n, d);
  helper_bound(n, d);
  r := n / d;
}

method answer(q: i64) returns (r: i64)
  requires valid_query(q)
  ensures r >= 1
  ensures answer_ok(q, r)
{
  p25();
  var p: int := 1;
  var c: int := 0;
  while p - 1 < q
    invariant 0 <= c <= 25
    invariant p == power2(c)
    invariant p >= 1
    invariant c >= 1 ==> power2(c - 1) - 1 < q
    decreases 25 - c
  {
    p := p * 2;
    c := c + 1;
  }
  if p - 1 > q {
    r := p - 1;
  } else {
    r := lpd(q);
  }
  assert (((((1 <= c && c <= 26) && power2(c) - 1 >= q) && (c == 1 || power2(c - 1) - 1 < q)) && (power2(c) - 1 > q ==> r == power2(c) - 1)) && (power2(c) - 1 == q ==> r == (if power2(c) - 1 <= 1 then 1 else largest_proper_divisor(power2(c) - 1))));
}

lemma results_ok(queries: seq<int>, results: seq<int>)
  requires |results| == |queries|
  requires forall j: int :: 0 <= j < |results| ==> results[j] >= 1 && answer_ok(queries[j], results[j])
  ensures valid_results(queries, results)
{
  forall j: int | 0 <= j && j < |queries|
    ensures exists c: int :: (((((1 <= c && c <= 26) && power2(c) - 1 >= queries[j]) && (c == 1 || power2(c - 1) - 1 < queries[j])) && (power2(c) - 1 > queries[j] ==> results[j] == power2(c) - 1)) && (power2(c) - 1 == queries[j] ==> results[j] == (if power2(c) - 1 <= 1 then 1 else largest_proper_divisor(power2(c) - 1))))
  {
    assert answer_ok(queries[j], results[j]);
  }
}

method solve(queries: vec<i64>) returns (results: vec<i64>)
  requires valid_queries(queries)
  ensures valid_results(queries, results)
{
  var res: seq<i64> := [];
  var i := 0;
  while i < |queries|
    invariant 0 <= i <= |queries|
    invariant |res| == i
    invariant forall j: int :: 0 <= j < i ==> res[j] >= 1 && answer_ok(queries[j], res[j])
  {
    var r := answer(queries[i]);
    res := res + [r];
    i := i + 1;
  }
  results_ok(queries, res);
  results := res;
}
