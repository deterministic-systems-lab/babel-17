//== preamble
ghost function f(n: int, x: int): int
  requires (x > 0 && n >= x) && n % x == 0
{
  n / x + x * (n / x) * (n / x - 1) / 2
}

ghost predicate is_divisor(d: int, n: int)
{
  d > 0 && tmod(n, d) == 0
}

ghost predicate is_sorted(s: seq<int>)
{
  forall i: int, j: int :: (0 <= i && i < j) && j < |s| ==> s[i] <= s[j]
}

ghost predicate no_duplicates(s: seq<int>)
{
  forall i: int, j: int :: (0 <= i && i < j) && j < |s| ==> s[i] != s[j]
}
//== signature
method solve(n: i64) returns (result: vec<i64>)
  requires n >= 2
  requires in_i64(n * (n - 1))
  ensures no_duplicates(result)
  ensures is_sorted(result)
  ensures forall v: int :: v in result ==> (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d)))
  ensures forall v: int :: (1 <= v && v <= n * n) && (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d))) ==> v in result
  ensures |result| > 0
//== solution
lemma tmod_is_mod(k: int, b: int)
  requires k >= 0 && b >= 1
  ensures tmod(k, b) == k % b
{
  assert k == b * (k / b) + k % b;
}

lemma mul_le(a: int, b: int, c: int)
  requires 0 <= a <= b && 0 <= c
  ensures 0 <= a * c <= b * c
{
}

// f, compiled; opaque, so that its products stay out of the proofs that don't need them
function {:opaque} fval(n: int, d: int): int
  requires n >= 1 && 1 <= d <= n && n % d == 0
{
  n / d + d * (n / d) * (n / d - 1) / 2
}

lemma quot(n: int, d: int)
  requires n >= 1 && 1 <= d <= n && n % d == 0
  ensures n == d * (n / d)
  ensures 1 <= n / d <= n
  ensures fval(n, d) == n / d + n * (n / d - 1) / 2
{
  reveal fval();
  var y := n / d;
  assert n == d * y + n % d;
  assert n == d * y;
  if y < 1 {
    mul_le(0, -y, d);
    assert false;
  }
  mul_le(1, d, y);
}

lemma fval_is_f(n: int, d: int)
  requires n >= 1 && 1 <= d <= n && n % d == 0
  ensures fval(n, d) == f(n, d)
{
  reveal fval();
}

lemma f_range(n: int, d: int)
  requires n >= 2 && 1 <= d <= n && n % d == 0
  ensures 1 <= fval(n, d) <= (if n >= 3 then n * (n - 1) else 3)
{
  quot(n, d);
  var y := n / d;
  var p := n * (y - 1);
  mul_le(0, y - 1, n);
  mul_le(y - 1, n - 1, n);
  assert 0 <= p <= n * (n - 1);
  assert fval(n, d) == y + p / 2;
  if n >= 3 {
    mul_le(2, n - 1, n);
    assert 2 * n <= n * (n - 1);
  }
}

lemma prod_dec(n: int, a: int, ya: int, b: int, yb: int)
  requires 1 <= a < b && 1 <= ya && 1 <= yb
  requires n == a * ya && n == b * yb
  ensures yb < ya
{
  if yb >= ya {
    mul_le(ya, yb, a);
    mul_le(a + 1, b, yb);
    assert (a + 1) * yb == a * yb + yb;
    assert false;
  }
}

lemma f_dec(n: int, a: int, b: int)
  requires n >= 1 && 1 <= a < b <= n && n % a == 0 && n % b == 0
  ensures fval(n, b) < fval(n, a)
{
  quot(n, a);
  quot(n, b);
  var ya, yb := n / a, n / b;
  prod_dec(n, a, ya, b, yb);
  mul_le(yb - 1, ya - 1, n);
  var pa, pb := n * (ya - 1), n * (yb - 1);
  assert pb <= pa;
  assert fval(n, a) == ya + pa / 2;
  assert fval(n, b) == yb + pb / 2;
}

ghost predicate {:opaque} strictly_inc(s: seq<int>)
{
  forall i: int, j: int :: 0 <= i < j < |s| ==> s[i] < s[j]
}

lemma inc_push(s: seq<int>, v: int)
  requires strictly_inc(s)
  requires |s| > 0 ==> s[|s| - 1] < v
  ensures strictly_inc(s + [v])
{
  reveal strictly_inc();
}

lemma inc_sorted(s: seq<int>)
  requires strictly_inc(s)
  ensures no_duplicates(s) && is_sorted(s)
{
  reveal strictly_inc();
}

// every element of res, k, is fval(n, ds[k]) for a divisor ds[k] above d
ghost predicate {:opaque} sound(n: int, d: int, res: seq<int>, ds: seq<int>)
  requires n >= 1
{
  |ds| == |res|
  && forall k: int :: 0 <= k < |res| ==> 0 < ds[k] && d < ds[k] <= n && n % ds[k] == 0 && res[k] == fval(n, ds[k])
}

// fval(n, e) is in res for every divisor e above d
ghost predicate {:opaque} complete(n: int, d: int, res: seq<int>)
  requires n >= 1
{
  forall e: int :: 0 < e && d < e <= n && n % e == 0 ==> fval(n, e) in res
}

lemma push_step(n: int, d: int, res: seq<int>, ds: seq<int>, v: int)
  requires n >= 1 && 1 <= d <= n && n % d == 0 && v == fval(n, d)
  requires sound(n, d, res, ds) && complete(n, d, res)
  ensures sound(n, d - 1, res + [v], ds + [d]) && complete(n, d - 1, res + [v])
{
  reveal sound();
  reveal complete();
}

lemma skip_step(n: int, d: int, res: seq<int>, ds: seq<int>)
  requires n >= 1 && 1 <= d <= n && n % d != 0
  requires sound(n, d, res, ds) && complete(n, d, res)
  ensures sound(n, d - 1, res, ds) && complete(n, d - 1, res)
{
  reveal sound();
  reveal complete();
}

lemma finish_sound(n: int, res: seq<int>, ds: seq<int>)
  requires n >= 2
  requires sound(n, 0, res, ds)
  ensures forall v: int :: v in res ==> (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d)))
{
  reveal sound();
  forall v: int | v in res
    ensures exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d))
  {
    var k :| 0 <= k < |res| && res[k] == v;
    var e := ds[k];
    tmod_is_mod(n, e);
    fval_is_f(n, e);
    assert (1 <= e && e <= n) && (is_divisor(e, n) && v == f(n, e));
  }
}

lemma finish_complete(n: int, res: seq<int>)
  requires n >= 2
  requires complete(n, 0, res)
  ensures forall v: int :: (1 <= v && v <= n * n) && (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d))) ==> v in res
  ensures |res| > 0
{
  reveal complete();
  forall v: int | (1 <= v && v <= n * n) && (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d)))
    ensures v in res
  {
    var e :| (1 <= e && e <= n) && (is_divisor(e, n) && v == f(n, e));
    tmod_is_mod(n, e);
    fval_is_f(n, e);
    assert fval(n, e) in res;
  }
  assert n % n == 0;
  assert fval(n, n) in res;
}

method solve(n: i64) returns (result: vec<i64>)
  requires n >= 2
  requires in_i64(n * (n - 1))
  ensures no_duplicates(result)
  ensures is_sorted(result)
  ensures forall v: int :: v in result ==> (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d)))
  ensures forall v: int :: (1 <= v && v <= n * n) && (exists d: int :: (1 <= d && d <= n) && (is_divisor(d, n) && v == f(n, d))) ==> v in result
  ensures |result| > 0
{
  var res: seq<i64> := [];
  ghost var ds: seq<int> := [];
  assert strictly_inc(res) && sound(n, n, res, ds) && complete(n, n, res) by {
    reveal strictly_inc();
    reveal sound();
    reveal complete();
  }
  var d: int := n;
  while d >= 1
    invariant 0 <= d <= n
    invariant |ds| == |res| <= n - d
    invariant strictly_inc(res)
    invariant sound(n, d, res, ds)
    invariant complete(n, d, res)
    invariant |res| > 0 ==> d < ds[|res| - 1] <= n && n % ds[|res| - 1] == 0 && res[|res| - 1] == fval(n, ds[|res| - 1])
    decreases d
  {
    if n % d == 0 {
      f_range(n, d);
      var v: i64 := fval(n, d);
      if |res| > 0 {
        f_dec(n, d, ds[|res| - 1]);
      }
      inc_push(res, v);
      push_step(n, d, res, ds, v);
      res := res + [v];
      ds := ds + [d];
    } else {
      skip_step(n, d, res, ds);
    }
    d := d - 1;
  }
  inc_sorted(res);
  finish_sound(n, res, ds);
  finish_complete(n, res);
  result := res;
}
