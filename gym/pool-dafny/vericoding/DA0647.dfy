//== preamble
ghost predicate valid_solution(a: int, b: int, c: int, d: int, e: int, f: int, total_mass: int, sugar_mass: int)
{
  (((total_mass > 0) && (sugar_mass >= 0)) && (total_mass <= f)) && (sugar_mass <= total_mass)
}

ghost predicate fits(p: int, q: int, m: int, i: int)
  requires q >= 1
{
  tmod(m - p * i, q) == 0
}

ghost predicate makes(p: int, q: int, m: int)
  requires p >= 1
  requires q >= 1
{
  exists i: int :: ((0 <= i) && (i <= tdiv(m, p))) && fits(p, q, m, i)
}
//== signature
method solve(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) returns (total_mass: i64, sugar_mass: i64)
  requires 1 <= a
  requires a < b
  requires b <= 30
  requires 1 <= c
  requires c < d
  requires d <= 30
  requires 1 <= e
  requires e <= 100
  requires 100 * a <= f
  requires f <= 3000
  ensures valid_solution(a, b, c, d, e, f, total_mass, sugar_mass)
  ensures total_mass >= 0
  ensures sugar_mass >= 0
  ensures total_mass <= f
  ensures sugar_mass <= total_mass
  ensures exists water_units: int :: ((water_units > 0) && (water_units == tdiv(total_mass - sugar_mass, 100))) && (total_mass == water_units * 100 + sugar_mass)
  ensures exists water_units: int :: ((water_units > 0) && (water_units == tdiv(total_mass - sugar_mass, 100))) && (sugar_mass <= water_units * e)
  ensures exists i1: int, j1: int, i2: int, j2: int {:trigger fits(a, b, tdiv(total_mass - sugar_mass, 100), i1), fits(c, d, sugar_mass, i2), b * j1, d * j2} :: ((((i1 >= 0) && (j1 >= 0)) && ((i2 >= 0) && (j2 >= 0))) && (((i1 <= 30 / a) && (j1 <= 30 / b)) && ((i2 <= 3000 / c) && (j2 <= 3000 / d)))) && ((((j1 == tdiv(tdiv(total_mass - sugar_mass, 100) - a * i1, b)) && fits(a, b, tdiv(total_mass - sugar_mass, 100), i1)) && ((i2 <= tdiv(sugar_mass, c)) && ((j2 == tdiv(sugar_mass - c * i2, d)) && fits(c, d, sugar_mass, i2)))) && (((total_mass == (a * i1 + b * j1) * 100 + (c * i2 + d * j2)) && (sugar_mass == c * i2 + d * j2)) && (a * i1 + b * j1 > 0)))
  ensures total_mass > 0
  ensures forall w: int :: (((1 <= w) && (w <= f / 100)) && makes(a, b, w)) ==> (forall s: int :: (((0 <= s) && (s <= f - 100 * w)) && (s <= e * w)) ==> ((s * total_mass <= sugar_mass * (100 * w + s)) || !makes(c, d, s)))
//== solution
ghost function cap(e: int, f: int, w: int): int
{
  if f - 100 * w <= e * w then f - 100 * w else e * w
}

ghost function best_sugar(c: int, d: int, s: int): int
  requires c >= 1
  requires d >= 1
  decreases s
{
  if s <= 0 then 0 else if makes(c, d, s) then s else best_sugar(c, d, s - 1)
}

ghost predicate beats(c: int, d: int, e: int, f: int, v: int, bs: int, bt: int)
  requires c >= 1
  requires d >= 1
{
  best_sugar(c, d, cap(e, f, v)) * bt <= bs * (100 * v + best_sugar(c, d, cap(e, f, v)))
}

lemma mul_le(x: int, y: int, z: int)
  requires x <= y && z >= 0
  ensures x * z <= y * z
{
  assert (y - x) * z >= 0;
}

lemma makes_zero(p: int, q: int)
  requires p >= 1 && q >= 1
  ensures makes(p, q, 0)
{
  assert tdiv(0, p) == 0;
  assert fits(p, q, 0, 0);
}

lemma best_sugar_props(c: int, d: int, s: int)
  requires c >= 1 && d >= 1
  ensures 0 <= best_sugar(c, d, s)
  ensures s >= 0 ==> best_sugar(c, d, s) <= s
  ensures makes(c, d, best_sugar(c, d, s))
  decreases s
{
  makes_zero(c, d);
  if s > 0 {
    best_sugar_props(c, d, s - 1);
  }
}

lemma best_sugar_max(c: int, d: int, s: int, t: int)
  requires c >= 1 && d >= 1 && 0 <= t <= s && makes(c, d, t)
  ensures t <= best_sugar(c, d, s)
  decreases s
{
  if s > 0 && !makes(c, d, s) {
    best_sugar_max(c, d, s - 1, t);
  }
}

// x1 / y1 <= x2 / y2 <= x3 / y3, for positive denominators
lemma frac_trans(x1: int, y1: int, x2: int, y2: int, x3: int, y3: int)
  requires y1 > 0 && y2 > 0 && y3 > 0
  requires x1 * y2 <= x2 * y1
  requires x2 * y3 <= x3 * y2
  ensures x1 * y3 <= x3 * y1
{
  mul_le(x1 * y2, x2 * y1, y3);
  mul_le(x2 * y3, x3 * y2, y1);
  assert (x1 * y2) * y3 == (x1 * y3) * y2;
  assert (x2 * y1) * y3 == (x2 * y3) * y1;
  assert (x3 * y2) * y1 == (x3 * y1) * y2;
  if x1 * y3 > x3 * y1 {
    mul_le(x3 * y1 + 1, x1 * y3, y2);
    assert (x3 * y1 + 1) * y2 == (x3 * y1) * y2 + y2;
    assert false;
  }
}

lemma keep_best(c: int, d: int, e: int, f: int, v: int, bs: int, bt: int, m: int, tw: int)
  requires c >= 1 && d >= 1 && 1 <= v && bt > 0 && tw > 0
  requires beats(c, d, e, f, v, bs, bt)
  requires bs * tw <= m * bt
  ensures beats(c, d, e, f, v, m, tw)
{
  var x := best_sugar(c, d, cap(e, f, v));
  best_sugar_props(c, d, cap(e, f, v));
  frac_trans(x, 100 * v + x, bs, bt, m, tw);
}

// a mixture with more sugar in the same water is no less dense
lemma denser(s: int, x: int, y: int)
  requires 0 <= s <= x && y >= 0
  ensures s * (y + x) <= x * (y + s)
{
  mul_le(s, x, y);
  assert s * (y + x) == s * y + s * x;
  assert x * (y + s) == x * y + x * s;
}

lemma final_point(c: int, d: int, e: int, f: int, w: int, s: int, bs: int, bt: int)
  requires c >= 1 && d >= 1 && 1 <= w && 0 <= s && s <= f - 100 * w && s <= e * w && makes(c, d, s) && bt > 0
  requires beats(c, d, e, f, w, bs, bt)
  ensures s * bt <= bs * (100 * w + s)
{
  var x := best_sugar(c, d, cap(e, f, w));
  best_sugar_max(c, d, cap(e, f, w), s);
  best_sugar_props(c, d, cap(e, f, w));
  var y := 100 * w;
  denser(s, x, y);
  assert x * bt <= bs * (y + x);
  frac_trans(s, y + s, x, y + x, bs, bt);
}

lemma div_le(x: int, y: int, k: int)
  requires k >= 1 && 0 <= x <= y
  ensures x / k <= y / k
{
  assert x == k * (x / k) + x % k;
  assert y == k * (y / k) + y % k;
  if x / k > y / k {
    mul_le(y / k + 1, x / k, k);
    assert false;
  }
}

// makes's witness i splits x into p * i + q * j
lemma split(x: int, p: int, q: int, i: int)
  requires p >= 1 && q >= 1 && 0 <= x && 0 <= i && i <= tdiv(x, p) && fits(p, q, x, i)
  ensures p * i <= x
  ensures (x - p * i) / q >= 0
  ensures tdiv(x - p * i, q) == (x - p * i) / q
  ensures p * i + q * ((x - p * i) / q) == x
{
  assert x == p * (x / p) + x % p;
  mul_le(i, x / p, p);
  var r := x - p * i;
  assert tmod(r, q) == r % q;
  assert r == q * (r / q) + r % q;
}

method can_make(p: int, q: int, m: int) returns (ok: bool)
  requires p >= 1 && q >= 1 && m >= 0
  ensures ok == makes(p, q, m)
{
  var top := m / p;
  assert top == tdiv(m, p);
  var i := 0;
  while i <= top
    invariant 0 <= i <= top + 1
    invariant forall k: int :: 0 <= k < i ==> !fits(p, q, m, k)
  {
    if tmod(m - p * i, q) == 0 {
      assert fits(p, q, m, i);
      return true;
    }
    i := i + 1;
  }
  return false;
}

method find_sugar(c: int, d: int, lim: int) returns (m: int)
  requires c >= 1 && d >= 1 && lim >= 0
  ensures m == best_sugar(c, d, lim)
{
  var s := lim;
  while s > 0
    invariant 0 <= s <= lim
    invariant best_sugar(c, d, s) == best_sugar(c, d, lim)
    decreases s
  {
    var ok := can_make(c, d, s);
    if ok {
      return s;
    }
    s := s - 1;
  }
  return 0;
}

lemma optimal(a: int, b: int, c: int, d: int, e: int, f: int, total_mass: int, sugar_mass: int)
  requires 1 <= a && a < b && 1 <= c && c < d && total_mass > 0
  requires forall v: int :: 1 <= v < f / 100 + 1 && makes(a, b, v) ==> beats(c, d, e, f, v, sugar_mass, total_mass)
  ensures forall w: int :: (((1 <= w) && (w <= f / 100)) && makes(a, b, w)) ==> (forall s: int :: (((0 <= s) && (s <= f - 100 * w)) && (s <= e * w)) ==> ((s * total_mass <= sugar_mass * (100 * w + s)) || !makes(c, d, s)))
{
  forall w: int, s: int | 1 <= w <= f / 100 && makes(a, b, w) && 0 <= s <= f - 100 * w && s <= e * w && makes(c, d, s)
    ensures s * total_mass <= sugar_mass * (100 * w + s)
  {
    final_point(c, d, e, f, w, s, sugar_mass, total_mass);
  }
}

lemma water(e: int, bw: int, total_mass: int, sugar_mass: int)
  requires 1 <= bw && 0 <= sugar_mass <= e * bw && total_mass == 100 * bw + sugar_mass
  ensures exists water_units: int :: ((water_units > 0) && (water_units == tdiv(total_mass - sugar_mass, 100))) && (total_mass == water_units * 100 + sugar_mass)
  ensures exists water_units: int :: ((water_units > 0) && (water_units == tdiv(total_mass - sugar_mass, 100))) && (sugar_mass <= water_units * e)
{
  assert total_mass - sugar_mass == 100 * bw;
  assert tdiv(total_mass - sugar_mass, 100) == bw;
  assert bw * e == e * bw;
  assert (bw > 0 && bw == tdiv(total_mass - sugar_mass, 100)) && total_mass == bw * 100 + sugar_mass;
  assert (bw > 0 && bw == tdiv(total_mass - sugar_mass, 100)) && sugar_mass <= bw * e;
}

// the third exists, from its witnesses
lemma intro(a: int, b: int, c: int, d: int, total_mass: int, sugar_mass: int, i1: int, j1: int, i2: int, j2: int)
  requires 1 <= a && a < b && 1 <= c && c < d
  requires (((i1 >= 0) && (j1 >= 0)) && ((i2 >= 0) && (j2 >= 0))) && (((i1 <= 30 / a) && (j1 <= 30 / b)) && ((i2 <= 3000 / c) && (j2 <= 3000 / d)))
  requires ((j1 == tdiv(tdiv(total_mass - sugar_mass, 100) - a * i1, b)) && fits(a, b, tdiv(total_mass - sugar_mass, 100), i1)) && ((i2 <= tdiv(sugar_mass, c)) && ((j2 == tdiv(sugar_mass - c * i2, d)) && fits(c, d, sugar_mass, i2)))
  requires ((total_mass == (a * i1 + b * j1) * 100 + (c * i2 + d * j2)) && (sugar_mass == c * i2 + d * j2)) && (a * i1 + b * j1 > 0)
  ensures exists i1: int, j1: int, i2: int, j2: int {:trigger fits(a, b, tdiv(total_mass - sugar_mass, 100), i1), fits(c, d, sugar_mass, i2), b * j1, d * j2} :: ((((i1 >= 0) && (j1 >= 0)) && ((i2 >= 0) && (j2 >= 0))) && (((i1 <= 30 / a) && (j1 <= 30 / b)) && ((i2 <= 3000 / c) && (j2 <= 3000 / d)))) && ((((j1 == tdiv(tdiv(total_mass - sugar_mass, 100) - a * i1, b)) && fits(a, b, tdiv(total_mass - sugar_mass, 100), i1)) && ((i2 <= tdiv(sugar_mass, c)) && ((j2 == tdiv(sugar_mass - c * i2, d)) && fits(c, d, sugar_mass, i2)))) && (((total_mass == (a * i1 + b * j1) * 100 + (c * i2 + d * j2)) && (sugar_mass == c * i2 + d * j2)) && (a * i1 + b * j1 > 0)))
{
}

lemma counts(a: int, b: int, c: int, d: int, bw: int, total_mass: int, sugar_mass: int)
  requires 1 <= a && a < b && 1 <= c && c < d
  requires 1 <= bw <= 30 && 0 <= sugar_mass <= 3000 && total_mass == 100 * bw + sugar_mass
  requires makes(a, b, bw) && makes(c, d, sugar_mass)
  ensures exists i1: int, j1: int, i2: int, j2: int {:trigger fits(a, b, tdiv(total_mass - sugar_mass, 100), i1), fits(c, d, sugar_mass, i2), b * j1, d * j2} :: ((((i1 >= 0) && (j1 >= 0)) && ((i2 >= 0) && (j2 >= 0))) && (((i1 <= 30 / a) && (j1 <= 30 / b)) && ((i2 <= 3000 / c) && (j2 <= 3000 / d)))) && ((((j1 == tdiv(tdiv(total_mass - sugar_mass, 100) - a * i1, b)) && fits(a, b, tdiv(total_mass - sugar_mass, 100), i1)) && ((i2 <= tdiv(sugar_mass, c)) && ((j2 == tdiv(sugar_mass - c * i2, d)) && fits(c, d, sugar_mass, i2)))) && (((total_mass == (a * i1 + b * j1) * 100 + (c * i2 + d * j2)) && (sugar_mass == c * i2 + d * j2)) && (a * i1 + b * j1 > 0)))
{
  var bs := sugar_mass;
  assert total_mass - sugar_mass == 100 * bw;
  assert tdiv(total_mass - sugar_mass, 100) == bw;
  var i :| 0 <= i <= tdiv(bw, a) && fits(a, b, bw, i);
  var k :| 0 <= k <= tdiv(bs, c) && fits(c, d, bs, k);
  split(bw, a, b, i);
  split(bs, c, d, k);
  div_le(bw, 30, a);
  div_le(bw - a * i, 30, b);
  div_le(bs, 3000, c);
  div_le(bs - c * k, 3000, d);
  var j1 := (bw - a * i) / b;
  var j2 := (bs - c * k) / d;
  assert a * i + b * j1 == bw;
  assert c * k + d * j2 == bs;
  intro(a, b, c, d, total_mass, sugar_mass, i, j1, k, j2);
}

method search(a: int, b: int, c: int, d: int, e: int, f: int) returns (bt: int, bs: int, bw: int)
  requires 1 <= a && a < b && 1 <= c && c < d && 1 <= e && 100 * a <= f
  ensures 1 <= bw <= f / 100
  ensures makes(a, b, bw) && makes(c, d, bs)
  ensures 0 <= bs <= e * bw
  ensures bt == 100 * bw + bs && bt <= f
  ensures forall v: int :: 1 <= v < f / 100 + 1 && makes(a, b, v) ==> beats(c, d, e, f, v, bs, bt)
{
  makes_zero(c, d);
  assert a / a == 1;
  assert fits(a, b, a, 1);
  assert makes(a, b, a);
  var top := f / 100;
  bt := 100 * a;
  bs := 0;
  bw := a;
  var w := 1;
  while w <= top
    invariant 1 <= w <= top + 1
    invariant 1 <= bw <= top
    invariant makes(a, b, bw)
    invariant makes(c, d, bs)
    invariant 0 <= bs <= e * bw
    invariant bt == 100 * bw + bs
    invariant bt <= f
    invariant forall v: int :: 1 <= v < w && makes(a, b, v) ==> beats(c, d, e, f, v, bs, bt)
  {
    var wok := can_make(a, b, w);
    if wok {
      var room := f - 100 * w;
      var lim := if room <= e * w then room else e * w;
      assert lim == cap(e, f, w);
      var m := find_sugar(c, d, lim);
      best_sugar_props(c, d, lim);
      var tw := 100 * w + m;
      if m * bt > bs * tw {
        forall v: int | 1 <= v < w && makes(a, b, v)
          ensures beats(c, d, e, f, v, m, tw)
        {
          keep_best(c, d, e, f, v, bs, bt, m, tw);
        }
        assert beats(c, d, e, f, w, m, tw);
        bt, bs, bw := tw, m, w;
      } else {
        assert beats(c, d, e, f, w, bs, bt);
      }
    }
    w := w + 1;
  }
}

method solve(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) returns (total_mass: i64, sugar_mass: i64)
  requires 1 <= a
  requires a < b
  requires b <= 30
  requires 1 <= c
  requires c < d
  requires d <= 30
  requires 1 <= e
  requires e <= 100
  requires 100 * a <= f
  requires f <= 3000
  ensures valid_solution(a, b, c, d, e, f, total_mass, sugar_mass)
  ensures total_mass >= 0
  ensures sugar_mass >= 0
  ensures total_mass <= f
  ensures sugar_mass <= total_mass
  ensures exists water_units: int :: ((water_units > 0) && (water_units == tdiv(total_mass - sugar_mass, 100))) && (total_mass == water_units * 100 + sugar_mass)
  ensures exists water_units: int :: ((water_units > 0) && (water_units == tdiv(total_mass - sugar_mass, 100))) && (sugar_mass <= water_units * e)
  ensures exists i1: int, j1: int, i2: int, j2: int {:trigger fits(a, b, tdiv(total_mass - sugar_mass, 100), i1), fits(c, d, sugar_mass, i2), b * j1, d * j2} :: ((((i1 >= 0) && (j1 >= 0)) && ((i2 >= 0) && (j2 >= 0))) && (((i1 <= 30 / a) && (j1 <= 30 / b)) && ((i2 <= 3000 / c) && (j2 <= 3000 / d)))) && ((((j1 == tdiv(tdiv(total_mass - sugar_mass, 100) - a * i1, b)) && fits(a, b, tdiv(total_mass - sugar_mass, 100), i1)) && ((i2 <= tdiv(sugar_mass, c)) && ((j2 == tdiv(sugar_mass - c * i2, d)) && fits(c, d, sugar_mass, i2)))) && (((total_mass == (a * i1 + b * j1) * 100 + (c * i2 + d * j2)) && (sugar_mass == c * i2 + d * j2)) && (a * i1 + b * j1 > 0)))
  ensures total_mass > 0
  ensures forall w: int :: (((1 <= w) && (w <= f / 100)) && makes(a, b, w)) ==> (forall s: int :: (((0 <= s) && (s <= f - 100 * w)) && (s <= e * w)) ==> ((s * total_mass <= sugar_mass * (100 * w + s)) || !makes(c, d, s)))
{
  var bt, bs, bw := search(a, b, c, d, e, f);
  optimal(a, b, c, d, e, f, bt, bs);
  water(e, bw, bt, bs);
  counts(a, b, c, d, bw, bt, bs);
  total_mass, sugar_mass := bt, bs;
}
