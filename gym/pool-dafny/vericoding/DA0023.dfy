//== preamble
ghost function get_entrance(apt: int, m: int, k: int): int
  requires apt >= 1
  requires m > 0 && k > 0
{
  (apt - 1) / (m * k)
}

lemma floor_nonneg(apt: int, m: int, k: int)
  requires apt >= 1
  requires m > 0 && k > 0
  ensures (apt - 1) - get_entrance(apt, m, k) * m * k >= 0
{
  var x, d := apt - 1, m * k;
  assert x == d * (x / d) + x % d;
  assert (x / d) * m * k == d * (x / d);
}

ghost function get_floor(apt: int, m: int, k: int): int
  requires apt >= 1
  requires m > 0 && k > 0
  ensures get_floor(apt, m, k) >= 0
{
  floor_nonneg(apt, m, k);
  ((apt - 1) - get_entrance(apt, m, k) * m * k) / k
}

ghost function min_travel_time(floors: int): int
  requires floors >= 0
{
  if 5 * floors < 10 + floors then 5 * floors else 10 + floors
}

ghost function min_entrance_distance(entrance_a: int, entrance_b: int, n: int): int
  requires n > 0
{
  if tmod(entrance_b - entrance_a + n, n) <= tmod(entrance_a - entrance_b + n, n)
  then tmod(entrance_b - entrance_a + n, n)
  else tmod(entrance_a - entrance_b + n, n)
}
//== signature
method solve(n: i64, m: i64, k: i64, a: i64, b: i64) returns (result: i64)
  requires n > 0
  requires m > 0
  requires k > 0
  requires 1 <= a
  requires a <= n * m * k
  requires 1 <= b
  requires b <= n * m * k
  requires a != b
  requires get_entrance(a, m, k) == get_entrance(b, m, k) ==>
    in_i64(min_travel_time(if get_floor(a, m, k) >= get_floor(b, m, k)
                           then get_floor(a, m, k) - get_floor(b, m, k)
                           else get_floor(b, m, k) - get_floor(a, m, k)))
  requires get_entrance(a, m, k) != get_entrance(b, m, k) ==>
    in_i64(min_travel_time(get_floor(a, m, k))
           + 15 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)
           + min_travel_time(get_floor(b, m, k)))
  ensures result >= 0
  ensures get_entrance(a, m, k) == get_entrance(b, m, k) ==>
    result == min_travel_time(if get_floor(a, m, k) >= get_floor(b, m, k)
                              then get_floor(a, m, k) - get_floor(b, m, k)
                              else get_floor(b, m, k) - get_floor(a, m, k))
  ensures get_entrance(a, m, k) != get_entrance(b, m, k) ==>
    result == min_travel_time(get_floor(a, m, k))
              + 15 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)
              + min_travel_time(get_floor(b, m, k))
//== solution
lemma distance_nonneg(ea: int, eb: int, n: int)
  requires 0 <= ea < n && 0 <= eb < n
  ensures 0 <= min_entrance_distance(ea, eb, n) < n
{
  assert tmod(eb - ea + n, n) == (eb - ea + n) % n;
  assert tmod(ea - eb + n, n) == (ea - eb + n) % n;
}

lemma bounds(apt: int, n: int, m: int, k: int)
  requires 1 <= apt <= n * m * k
  requires n > 0 && m > 0 && k > 0
  ensures 0 <= get_entrance(apt, m, k) < n
  ensures get_floor(apt, m, k) >= 0
{
  var x, d := apt - 1, m * k;
  assert d > 0;
  assert n * m * k == n * d;
  var e := x / d;
  assert x == d * e + x % d && 0 <= x % d < d;
  assert e >= 0;
  if e >= n {
    assert d * e >= d * n;
    assert false;
  }
  assert e * m * k == d * e;
  assert x - e * m * k == x % d;
}

method solve(n: i64, m: i64, k: i64, a: i64, b: i64) returns (result: i64)
  requires n > 0
  requires m > 0
  requires k > 0
  requires 1 <= a
  requires a <= n * m * k
  requires 1 <= b
  requires b <= n * m * k
  requires a != b
  requires get_entrance(a, m, k) == get_entrance(b, m, k) ==>
    in_i64(min_travel_time(if get_floor(a, m, k) >= get_floor(b, m, k)
                           then get_floor(a, m, k) - get_floor(b, m, k)
                           else get_floor(b, m, k) - get_floor(a, m, k)))
  requires get_entrance(a, m, k) != get_entrance(b, m, k) ==>
    in_i64(min_travel_time(get_floor(a, m, k))
           + 15 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)
           + min_travel_time(get_floor(b, m, k)))
  ensures result >= 0
  ensures get_entrance(a, m, k) == get_entrance(b, m, k) ==>
    result == min_travel_time(if get_floor(a, m, k) >= get_floor(b, m, k)
                              then get_floor(a, m, k) - get_floor(b, m, k)
                              else get_floor(b, m, k) - get_floor(a, m, k))
  ensures get_entrance(a, m, k) != get_entrance(b, m, k) ==>
    result == min_travel_time(get_floor(a, m, k))
              + 15 * min_entrance_distance(get_entrance(a, m, k), get_entrance(b, m, k), n)
              + min_travel_time(get_floor(b, m, k))
{
  bounds(a, n, m, k);
  bounds(b, n, m, k);
  var ea := (a - 1) / (m * k);
  var eb := (b - 1) / (m * k);
  var fa := ((a - 1) - ea * m * k) / k;
  var fb := ((b - 1) - eb * m * k) / k;
  assert ea == get_entrance(a, m, k) && eb == get_entrance(b, m, k);
  assert fa == get_floor(a, m, k) && fb == get_floor(b, m, k);
  if ea == eb {
    var gap := if fa >= fb then fa - fb else fb - fa;
    result := if 5 * gap < 10 + gap then 5 * gap else 10 + gap;
    assert result == min_travel_time(gap);
  } else {
    var dist := if tmod(eb - ea + n, n) <= tmod(ea - eb + n, n) then tmod(eb - ea + n, n) else tmod(ea - eb + n, n);
    assert dist == min_entrance_distance(ea, eb, n);
    distance_nonneg(ea, eb, n);
    var ta := if 5 * fa < 10 + fa then 5 * fa else 10 + fa;
    var tb := if 5 * fb < 10 + fb then 5 * fb else 10 + fb;
    assert ta == min_travel_time(fa) && tb == min_travel_time(fb);
    result := ta + 15 * dist + tb;
  }
}
