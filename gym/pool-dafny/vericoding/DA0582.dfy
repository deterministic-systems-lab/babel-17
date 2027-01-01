//== preamble
ghost function final_health(x: int, a: int, b: int): int
  requires a > 0 && b > 0
{
  if tmod(x, a + b) == 0 then a + b else tmod(x, a + b)
}

ghost function skips_needed(x: int, a: int): int
  requires a > 0
{
  tdiv(x + a - 1, a) - 1
}

ghost function plan_skips(h: seq<int>, c: seq<bool>, a: int, b: int, i: int): int
  requires a > 0 && b > 0
  requires (0 <= i && i <= |h|) && i <= |c|
  decreases i
{
  if i == 0
  then 0
  else plan_skips(h, c, a, b, i - 1) + (if c[i - 1] then skips_needed(final_health(h[i - 1], a, b), a) else 0)
}

ghost function plan_points(c: seq<bool>, i: int): int
  requires 0 <= i && i <= |c|
  decreases i
{
  if i == 0 then 0 else plan_points(c, i - 1) + (if c[i - 1] then 1 else 0)
}
//== signature
method solve_core(h: vec<i64>, n: i64, a: i64, b: i64, k: i64) returns (result: i64)
  requires |h| == n
  requires n > 0
  requires a > 0
  requires b > 0
  requires k >= 0
  requires in_i64(a + b)
  requires forall i: int :: 0 <= i < |h| ==> h[i] > 0
  ensures 0 <= result
  ensures result <= n
  ensures exists c: seq<bool> :: |c| == n && (plan_skips(h, c, a, b, n) <= k && plan_points(c, n) == result)
  ensures forall c: seq<bool> :: (|c| == n && plan_skips(h, c, a, b, n) <= k) ==> plan_points(c, n) <= result
//== solution
lemma div_unique(x: int, d: int, q: int, r: int)
  requires d > 0 && x == d * q + r && 0 <= r < d
  ensures x / d == q
{
  var q2 := x / d;
  assert x == d * q2 + x % d;
  if q2 > q {
    assert d * q2 >= d * (q + 1);
    assert false;
  }
  if q2 < q {
    assert d * q >= d * (q2 + 1);
    assert false;
  }
}

lemma ceil_eq(r: int, a: int)
  requires r >= 1 && a >= 1
  ensures tdiv(r + a - 1, a) - 1 == (r - 1) / a
{
  var q, m := (r - 1) / a, (r - 1) % a;
  assert r - 1 == a * q + m;
  assert r + a - 1 == a * (q + 1) + m;
  div_unique(r + a - 1, a, q + 1, m);
}

lemma final_eq(x: int, s: int)
  requires x >= 0 && s >= 1
  ensures tmod(x, s) == x % s
{
  assert x == s * (x / s) + x % s;
}

lemma zero(h: seq<int>, t: seq<bool>, a: int, b: int, i: int)
  requires a > 0 && b > 0 && |t| == |h| && 0 <= i <= |h|
  requires forall p: int :: 0 <= p < |t| ==> !t[p]
  ensures plan_points(t, i) == 0 && plan_skips(h, t, a, b, i) == 0
  decreases i
{
  if i > 0 {
    zero(h, t, a, b, i - 1);
  }
}

lemma points_le(c: seq<bool>, i: int)
  requires 0 <= i <= |c|
  ensures plan_points(c, i) <= i
  decreases i
{
  if i > 0 {
    points_le(c, i - 1);
  }
}

lemma all_true(c: seq<bool>, t: seq<bool>, i: int)
  requires |c| == |t| && 0 <= i <= |t|
  requires forall p: int :: 0 <= p < |t| ==> t[p]
  ensures plan_points(c, i) <= plan_points(t, i)
  decreases i
{
  if i > 0 {
    all_true(c, t, i - 1);
  }
}

lemma flip(h: seq<int>, t0: seq<bool>, a: int, b: int, j: int, i: int)
  requires a > 0 && b > 0 && |t0| == |h| && 0 <= j < |h| && !t0[j] && 0 <= i <= |h|
  ensures plan_points(t0[j := true], i) == plan_points(t0, i) + (if j < i then 1 else 0)
  ensures plan_skips(h, t0[j := true], a, b, i)
          == plan_skips(h, t0, a, b, i) + (if j < i then skips_needed(final_health(h[j], a, b), a) else 0)
  decreases i
{
  if i > 0 {
    flip(h, t0, a, b, j, i - 1);
  }
}

ghost function plan_weight(c: seq<bool>, v: int, i: int): int
  requires 0 <= i <= |c|
  decreases i
{
  if i == 0 then 0 else plan_weight(c, v, i - 1) + (if c[i - 1] then v else 0)
}

lemma weight_eq(c: seq<bool>, v: int, i: int)
  requires 0 <= i <= |c|
  ensures plan_weight(c, v, i) == v * plan_points(c, i)
  decreases i
{
  if i > 0 {
    weight_eq(c, v, i - 1);
    assert v * (plan_points(c, i - 1) + 1) == v * plan_points(c, i - 1) + v;
  }
}

lemma pot(h: seq<int>, c: seq<bool>, t: seq<bool>, a: int, b: int, v: int, i: int)
  requires a > 0 && b > 0 && |c| == |h| && |t| == |h| && 0 <= i <= |h|
  requires forall p: int :: 0 <= p < |h| && t[p] ==> skips_needed(final_health(h[p], a, b), a) <= v
  requires forall p: int :: 0 <= p < |h| && !t[p] ==> skips_needed(final_health(h[p], a, b), a) >= v
  ensures plan_skips(h, c, a, b, i) - plan_skips(h, t, a, b, i) >= plan_weight(c, v, i) - plan_weight(t, v, i)
  decreases i
{
  if i > 0 {
    pot(h, c, t, a, b, v, i - 1);
    var w := skips_needed(final_health(h[i - 1], a, b), a);
    assert plan_skips(h, c, a, b, i) == plan_skips(h, c, a, b, i - 1) + (if c[i - 1] then w else 0);
    assert plan_skips(h, t, a, b, i) == plan_skips(h, t, a, b, i - 1) + (if t[i - 1] then w else 0);
  }
}

lemma mul_gap(x: int, y: int, z: int)
  requires x < y && z >= 0
  ensures z * y - z * x >= z
{
  assert z * (y - x - 1) >= 0;
  assert z * y - z * x == z * (y - x - 1) + z;
}

lemma beat(h: seq<int>, c: seq<bool>, t: seq<bool>, a: int, b: int, v: int, k: int, rem: int, n: int)
  requires a > 0 && b > 0 && |h| == n && |t| == n && |c| == n
  requires forall p: int :: 0 <= p < |h| && t[p] ==> skips_needed(final_health(h[p], a, b), a) <= v
  requires forall p: int :: 0 <= p < |h| && !t[p] ==> skips_needed(final_health(h[p], a, b), a) >= v
  requires v >= 0 && v > rem && plan_skips(h, t, a, b, n) == k - rem
  requires plan_skips(h, c, a, b, n) <= k
  ensures plan_points(c, n) <= plan_points(t, n)
{
  pot(h, c, t, a, b, v, n);
  if plan_points(c, n) > plan_points(t, n) {
    weight_eq(c, v, n);
    weight_eq(t, v, n);
    mul_gap(plan_points(t, n), plan_points(c, n), v);
    assert false;
  }
}

method find_min(taken: seq<bool>, cs: seq<int>) returns (best: int)
  requires |taken| == |cs|
  ensures -1 <= best < |cs|
  ensures best == -1 ==> forall q: int :: 0 <= q < |cs| ==> taken[q]
  ensures best >= 0 ==> !taken[best]
  ensures best >= 0 ==> forall q: int :: 0 <= q < |cs| && !taken[q] ==> cs[best] <= cs[q]
{
  best := -1;
  var j := 0;
  while j < |cs|
    invariant 0 <= j <= |cs|
    invariant -1 <= best < j
    invariant best == -1 ==> forall q: int :: 0 <= q < j ==> taken[q]
    invariant best >= 0 ==> !taken[best]
    invariant best >= 0 ==> forall q: int :: 0 <= q < j && !taken[q] ==> cs[best] <= cs[q]
  {
    if !taken[j] {
      if best == -1 || cs[j] < cs[best] {
        best := j;
      }
    }
    j := j + 1;
  }
}

method costs(h: seq<int>, a: int, b: int) returns (cs: seq<int>)
  requires a > 0 && b > 0
  requires forall i: int :: 0 <= i < |h| ==> h[i] > 0
  ensures |cs| == |h|
  ensures forall p: int :: 0 <= p < |h| ==> cs[p] >= 0 && cs[p] == skips_needed(final_health(h[p], a, b), a)
{
  var s := a + b;
  cs := [];
  var i := 0;
  while i < |h|
    invariant 0 <= i <= |h|
    invariant |cs| == i
    invariant forall p: int :: 0 <= p < i ==> cs[p] >= 0 && cs[p] == skips_needed(final_health(h[p], a, b), a)
  {
    var r0 := h[i] % s;
    var r := if r0 == 0 then s else r0;
    final_eq(h[i], s);
    assert r == final_health(h[i], a, b);
    ceil_eq(r, a);
    cs := cs + [(r - 1) / a];
    i := i + 1;
  }
}

lemma best_all(taken: seq<bool>, n: int)
  requires |taken| == n
  requires forall p: int :: 0 <= p < n ==> taken[p]
  ensures forall c: seq<bool> :: |c| == n ==> plan_points(c, n) <= plan_points(taken, n)
{
  forall c: seq<bool> | |c| == n
    ensures plan_points(c, n) <= plan_points(taken, n)
  {
    all_true(c, taken, n);
  }
}

lemma best_beat(h: seq<int>, taken: seq<bool>, cs: seq<int>, a: int, b: int, best: int, k: int, rem: int, n: int)
  requires a > 0 && b > 0 && |h| == n && |taken| == n && |cs| == n && 0 <= best < n
  requires forall p: int :: 0 <= p < n ==> cs[p] >= 0 && cs[p] == skips_needed(final_health(h[p], a, b), a)
  requires forall p: int, q: int :: 0 <= p < n && 0 <= q < n && taken[p] && !taken[q] ==> cs[p] <= cs[q]
  requires !taken[best]
  requires forall q: int :: 0 <= q < n && !taken[q] ==> cs[best] <= cs[q]
  requires cs[best] > rem && plan_skips(h, taken, a, b, n) == k - rem
  ensures forall c: seq<bool> :: |c| == n && plan_skips(h, c, a, b, n) <= k ==> plan_points(c, n) <= plan_points(taken, n)
{
  forall c: seq<bool> | |c| == n && plan_skips(h, c, a, b, n) <= k
    ensures plan_points(c, n) <= plan_points(taken, n)
  {
    beat(h, c, taken, a, b, cs[best], k, rem, n);
  }
}

lemma all_le(n: int)
  requires n >= 0
  ensures forall c: seq<bool> :: |c| == n ==> plan_points(c, n) <= n
{
  forall c: seq<bool> | |c| == n
    ensures plan_points(c, n) <= n
  {
    points_le(c, n);
  }
}

method solve_core(h: vec<i64>, n: i64, a: i64, b: i64, k: i64) returns (result: i64)
  requires |h| == n
  requires n > 0
  requires a > 0
  requires b > 0
  requires k >= 0
  requires in_i64(a + b)
  requires forall i: int :: 0 <= i < |h| ==> h[i] > 0
  ensures 0 <= result
  ensures result <= n
  ensures exists c: seq<bool> :: |c| == n && (plan_skips(h, c, a, b, n) <= k && plan_points(c, n) == result)
  ensures forall c: seq<bool> :: (|c| == n && plan_skips(h, c, a, b, n) <= k) ==> plan_points(c, n) <= result
{
  var cs := costs(h, a, b);
  var taken: seq<bool> := seq(n, q => false);
  zero(h, taken, a, b, n);
  var rem: int := k;
  var cnt: int := 0;
  while cnt < n
    invariant 0 <= cnt <= n
    invariant 0 <= rem <= k
    invariant |taken| == n
    invariant cnt == plan_points(taken, n)
    invariant k - rem == plan_skips(h, taken, a, b, n)
    invariant forall p: int, q: int :: 0 <= p < n && 0 <= q < n && taken[p] && !taken[q] ==> cs[p] <= cs[q]
    decreases n - cnt
  {
    var best := find_min(taken, cs);
    if best == -1 {
      best_all(taken, n);
      assert |taken| == n && (plan_skips(h, taken, a, b, n) <= k && plan_points(taken, n) == cnt);
      return cnt;
    }
    if cs[best] > rem {
      best_beat(h, taken, cs, a, b, best, k, rem, n);
      assert |taken| == n && (plan_skips(h, taken, a, b, n) <= k && plan_points(taken, n) == cnt);
      return cnt;
    }
    flip(h, taken, a, b, best, n);
    taken := taken[best := true];
    rem := rem - cs[best];
    cnt := cnt + 1;
  }
  all_le(n);
  assert |taken| == n && (plan_skips(h, taken, a, b, n) <= k && plan_points(taken, n) == cnt);
  return cnt;
}
