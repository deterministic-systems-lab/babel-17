//== preamble
ghost predicate valid_candy_combination(red_count: int, blue_count: int, c: int, wr: int, wb: int)
{
  (red_count >= 0 && blue_count >= 0) && red_count * wr + blue_count * wb <= c
}

ghost function joy(red_count: int, blue_count: int, hr: int, hb: int): int
{
  red_count * hr + blue_count * hb
}

ghost function most_joy(r: int, c: int, hr: int, hb: int, wr: int, wb: int): int
  requires wb != 0
{
  joy(r, tdiv(c - r * wr, wb), hr, hb)
}
//== signature
method solve(c: i64, hr: i64, hb: i64, wr: i64, wb: i64) returns (result: i64)
  requires c >= 0
  requires c <= 500
  requires hr > 0
  requires hb > 0
  requires wr > 0
  requires wb > 0
  requires forall r: int :: 0 <= r && r <= tdiv(c, wr) ==> in_i64(most_joy(r, c, hr, hb, wr, wb))
  ensures result >= 0
  ensures exists red_count: int, blue_count: int ::
    ((0 <= red_count && red_count <= c / wr) && (0 <= blue_count && blue_count <= (c - red_count * wr) / wb))
    && (valid_candy_combination(red_count, blue_count, c, wr, wb) && result == joy(red_count, blue_count, hr, hb))
  ensures forall red_count: int, blue_count: int ::
    ((0 <= red_count && red_count <= c / wr) && (0 <= blue_count && blue_count <= (c - red_count * wr) / wb))
    && valid_candy_combination(red_count, blue_count, c, wr, wb)
    ==> joy(red_count, blue_count, hr, hb) <= result
//== solution
lemma mul_le(a: int, b: int, k: int)
  requires a <= b && k >= 0
  ensures a * k <= b * k
{
  assert b * k - a * k == (b - a) * k;
}

lemma div_nonneg(n: int, t: int)
  requires n >= 0 && t >= 1
  ensures n / t >= 0
{
  var q := n / t;
  assert n == q * t + n % t && n % t < t;
  if q < 0 {
    mul_le(q, -1, t);
    assert false;
  }
}

lemma le_div(g: int, n: int, t: int)
  requires t >= 1 && n >= 0 && 0 <= g <= n / t
  ensures 0 <= n / t && g * t <= n
{
  var q := n / t;
  assert n == q * t + n % t && 0 <= n % t;
  mul_le(g, q, t);
}

lemma more_blue(q: int, p: int, c: int, hr: int, hb: int, wr: int, wb: int)
  requires wb > 0 && hb > 0 && c - q * wr >= 0
  requires p <= (c - q * wr) / wb
  ensures joy(q, p, hr, hb) <= most_joy(q, c, hr, hb, wr, wb)
{
  var m := (c - q * wr) / wb;
  assert tdiv(c - q * wr, wb) == m;
  assert most_joy(q, c, hr, hb, wr, wb) == joy(q, m, hr, hb);
  mul_le(p, m, hb);
}

method solve(c: i64, hr: i64, hb: i64, wr: i64, wb: i64) returns (result: i64)
  requires c >= 0
  requires c <= 500
  requires hr > 0
  requires hb > 0
  requires wr > 0
  requires wb > 0
  requires forall r: int :: 0 <= r && r <= tdiv(c, wr) ==> in_i64(most_joy(r, c, hr, hb, wr, wb))
  ensures result >= 0
  ensures exists red_count: int, blue_count: int ::
    ((0 <= red_count && red_count <= c / wr) && (0 <= blue_count && blue_count <= (c - red_count * wr) / wb))
    && (valid_candy_combination(red_count, blue_count, c, wr, wb) && result == joy(red_count, blue_count, hr, hb))
  ensures forall red_count: int, blue_count: int ::
    ((0 <= red_count && red_count <= c / wr) && (0 <= blue_count && blue_count <= (c - red_count * wr) / wb))
    && valid_candy_combination(red_count, blue_count, c, wr, wb)
    ==> joy(red_count, blue_count, hr, hb) <= result
{
  var top := c / wr;
  assert tdiv(c, wr) == top;
  div_nonneg(c, wr);
  div_nonneg(c, wb);
  assert c - 0 * wr == c;
  var best := 0;
  ghost var br := 0;
  ghost var bb := 0;
  var r := 0;
  while r <= top
    invariant 0 <= r <= top + 1
    invariant 0 <= br <= top
    invariant 0 <= bb <= (c - br * wr) / wb
    invariant valid_candy_combination(br, bb, c, wr, wb)
    invariant best == joy(br, bb, hr, hb)
    invariant 0 <= best && in_i64(best)
    invariant forall q: int :: 0 <= q < r ==> most_joy(q, c, hr, hb, wr, wb) <= best
    decreases top - r
  {
    le_div(r, c, wr);
    var rest := c - r * wr;
    var bl := rest / wb;
    div_nonneg(rest, wb);
    le_div(bl, rest, wb);
    var v := r * hr + bl * hb;
    assert tdiv(rest, wb) == bl;
    assert v == most_joy(r, c, hr, hb, wr, wb);
    assert in_i64(most_joy(r, c, hr, hb, wr, wb));
    if v > best {
      best := v;
      br := r;
      bb := bl;
    }
    r := r + 1;
  }
  forall red_count: int, blue_count: int |
    ((0 <= red_count && red_count <= c / wr) && (0 <= blue_count && blue_count <= (c - red_count * wr) / wb))
    && valid_candy_combination(red_count, blue_count, c, wr, wb)
    ensures joy(red_count, blue_count, hr, hb) <= best
  {
    le_div(red_count, c, wr);
    more_blue(red_count, blue_count, c, hr, hb, wr, wb);
  }
  assert ((0 <= br && br <= c / wr) && (0 <= bb && bb <= (c - br * wr) / wb))
    && (valid_candy_combination(br, bb, c, wr, wb) && best == joy(br, bb, hr, hb));
  result := best;
}
