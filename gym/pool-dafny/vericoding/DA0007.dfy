//== preamble
ghost predicate is_strictly_increasing(s: seq<int>)
{
  forall i: int :: 0 <= i && i < |s| - 1 ==> s[i] < s[i + 1]
}

ghost predicate all_positive(s: seq<int>)
{
  forall i: int :: 0 <= i && i < |s| ==> s[i] > 0
}

ghost function sum(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum(s[1..])
}

ghost predicate valid_sequence(s: seq<int>, n: int, k: int)
{
  (|s| == k && all_positive(s)) && (is_strictly_increasing(s) && sum(s) == n)
}

ghost predicate is_possible(n: int, k: int)
{
  k * (k + 1) / 2 <= n
}

ghost predicate is_max_gcd(n: int, k: int, d: int)
{
  (d >= 1 && d * (k * (k + 1) / 2) <= n)
  && (tmod(n, d) == 0
      && (forall e: int :: (d < e && e <= n) && e * (k * (k + 1) / 2) <= n ==> tmod(n, e) != 0))
}
//== signature
method solve(n: i64, k: i64) returns (result: vec<i64>)
  requires n > 0
  requires k > 0
  requires n <= 12000
  ensures (|result| == 1 && result[0] == -1) || valid_sequence(result, n, k)
  ensures (|result| == 1 && result[0] == -1) == !is_possible(n, k)
  ensures forall d: int :: (1 <= d && d <= n) && is_max_gcd(n, k, d)
            ==> (forall i: int :: 0 <= i && i < |result| ==> tmod(result[i], d) == 0)
//== solution
lemma mul_le(a: int, b: int, c: int)
  requires a <= b
  requires c >= 0
  ensures c * a <= c * b
{
  assert c * b - c * a == c * (b - a);
}

lemma tri_ge(k: int)
  requires k >= 1
  ensures k * (k + 1) / 2 >= k
{
  mul_le(1, k, k);
  assert k * (k + 1) == k * k + k;
}

lemma tmod_pos(a: int, b: int)
  requires a >= 0
  requires b > 0
  ensures tmod(a, b) == a % b
{
  assert a == b * (a / b) + a % b;
}

lemma mul_mod(g: int, x: int)
  requires g >= 1
  ensures (g * x) % g == 0
{
  var a := g * x;
  var q, r := a / g, a % g;
  assert a == g * q + r && 0 <= r < g;
  assert g * (x - q) == r;
  if x - q >= 1 {
    mul_le(1, x - q, g);
  } else if x - q <= -1 {
    mul_le(x - q, -1, g);
  }
}

lemma le_div(g: int, n: int, t: int)
  requires t >= 1
  requires n >= 0
  requires 0 <= g <= n / t
  ensures g * t <= n
{
  mul_le(g, n / t, t);
  assert n == t * (n / t) + n % t;
}

lemma div_le(d: int, n: int, t: int)
  requires t >= 1
  requires n >= 0
  requires 0 <= d
  requires d * t <= n
  ensures d <= n / t
{
  assert n == t * (n / t) + n % t;
  if d > n / t {
    mul_le(n / t + 1, d, t);
    assert t * (n / t + 1) == t * (n / t) + t;
  }
}

lemma cof_ge(g: int, m: int, t: int, n: int)
  requires g >= 1
  requires n == g * m
  requires g * t <= n
  ensures t <= m
{
  if t > m {
    mul_le(m + 1, t, g);
    assert g * (m + 1) == g * m + g;
  }
}

lemma max_is_g(n: int, k: int, t: int, g: int, d: int)
  requires n > 0
  requires k >= 1
  requires t == k * (k + 1) / 2
  requires t >= 1
  requires 1 <= g <= n / t
  requires n % g == 0
  requires forall e: int :: g < e <= n / t ==> n % e != 0
  requires is_max_gcd(n, k, d)
  ensures d == g
{
  le_div(g, n, t);
  div_le(d, n, t);
  mul_le(1, t, g);
  tmod_pos(n, d);
  tmod_pos(n, g);
  if d < g {
    assert tmod(n, g) != 0;
  }
}

lemma sum_snoc(a: seq<int>, x: int)
  ensures sum(a + [x]) == sum(a) + x
  decreases |a|
{
  if |a| == 0 {
    assert a + [x] == [x];
  } else {
    assert (a + [x])[1..] == a[1..] + [x];
    sum_snoc(a[1..], x);
  }
}

method find_g(n: int, t: int) returns (g: int)
  requires 1 <= t <= n
  ensures 1 <= g <= n / t
  ensures n % g == 0
  ensures forall e: int :: g < e <= n / t ==> n % e != 0
{
  div_le(1, n, t);
  var top := n / t;
  g := top;
  while n % g != 0
    invariant 1 <= g <= top
    invariant forall e: int :: g < e <= top ==> n % e != 0
    decreases g
  {
    g := g - 1;
  }
}

lemma inc_snoc(s: seq<int>, x: int)
  requires is_strictly_increasing(s)
  requires |s| > 0 ==> s[|s| - 1] < x
  ensures is_strictly_increasing(s + [x])
{
}

// The loop's arithmetic: the next element g * i, and the sum after it.
lemma step(g: int, m: int, i: int, tt: int, n: int)
  requires g >= 1
  requires 1 <= i <= m
  requires n == g * m
  requires 2 * tt == i * i - i
  ensures 0 < g * i <= n
  ensures (g * i) % g == 0
  ensures g * (i - 1) < g * i
  ensures g * tt + g * i == g * (tt + i)
  ensures 2 * (tt + i) == (i + 1) * (i + 1) - (i + 1)
{
  mul_le(i, m, g);
  mul_le(1, i, g);
  mul_mod(g, i);
  assert g * i == g * (i - 1) + g;
  assert g * (tt + i) == g * tt + g * i;
  assert (i + 1) * (i + 1) == i * i + 2 * i + 1;
}

// The last element g * l, which brings the sum to n.
lemma last_step(g: int, m: int, k: int, t: int, tt: int, n: int, l: int)
  requires g >= 1
  requires k >= 1
  requires n == g * m
  requires t == k * (k + 1) / 2
  requires t <= m
  requires 2 * tt == k * k - k
  requires l == m - (t - k)
  ensures 0 < g * l <= n
  ensures (g * l) % g == 0
  ensures g * (k - 1) < g * l
  ensures g * tt + g * l == n
{
  assert k * (k + 1) == k * k + k;
  assert t == tt + k;
  mul_le(l, m, g);
  mul_le(k, l, g);
  mul_le(1, l, g);
  mul_mod(g, l);
  assert g * k == g * (k - 1) + g;
  assert g * (tt + l) == g * tt + g * l;
}

method build(g: int, m: int, k: int, t: int, n: int) returns (res: seq<int>)
  requires g >= 1
  requires k >= 1
  requires n == g * m
  requires t == k * (k + 1) / 2
  requires t <= m
  ensures valid_sequence(res, n, k)
  ensures forall j: int :: 0 <= j < |res| ==> 0 < res[j] <= n && res[j] % g == 0
{
  tri_ge(k);
  res := [];
  ghost var tt := 0;
  var i := 1;
  while i < k
    invariant 1 <= i <= k
    invariant |res| == i - 1
    invariant |res| > 0 ==> res[|res| - 1] == g * (i - 1)
    invariant forall j: int :: 0 <= j < |res| ==> 0 < res[j] <= n && res[j] % g == 0
    invariant is_strictly_increasing(res)
    invariant 2 * tt == i * i - i
    invariant sum(res) == g * tt
    decreases k - i
  {
    var x := g * i;
    step(g, m, i, tt, n);
    sum_snoc(res, x);
    inc_snoc(res, x);
    res := res + [x];
    tt := tt + i;
    i := i + 1;
  }
  var l := m - (t - k);
  last_step(g, m, k, t, tt, n, l);
  sum_snoc(res, g * l);
  inc_snoc(res, g * l);
  res := res + [g * l];
}

method solve(n: i64, k: i64) returns (result: vec<i64>)
  requires n > 0
  requires k > 0
  requires n <= 12000
  ensures (|result| == 1 && result[0] == -1) || valid_sequence(result, n, k)
  ensures (|result| == 1 && result[0] == -1) == !is_possible(n, k)
  ensures forall d: int :: (1 <= d && d <= n) && is_max_gcd(n, k, d)
            ==> (forall i: int :: 0 <= i && i < |result| ==> tmod(result[i], d) == 0)
{
  var t := k * (k + 1) / 2;
  tri_ge(k);
  if t > n {
    forall d: int | 1 <= d {
      mul_le(1, d, t);
    }
    return [-1];
  }
  var g := find_g(n, t);
  le_div(g, n, t);
  var m := n / g;
  assert n == g * m + n % g;
  cof_ge(g, m, t, n);
  var r := build(g, m, k, t, n);
  forall d: int | 1 <= d <= n && is_max_gcd(n, k, d)
    ensures d == g
  {
    max_is_g(n, k, t, g, d);
  }
  forall i: int | 0 <= i < |r| {
    tmod_pos(r[i], g);
  }
  result := r;
}
