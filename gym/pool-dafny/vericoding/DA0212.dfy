//== preamble
ghost function perimeter(w: int, h: int): int
  requires w >= 1 && h >= 1
{
  w * 2 + (h - 2) * 2
}

ghost function compute_sum(w: int, h: int, k: int): int
  requires (w >= 3 && h >= 3) && k >= 0
  requires w - 4 * k >= 3 && h - 4 * k >= 3
  decreases k
{
  if k == 0 then 0 else perimeter(w, h) + compute_sum(w - 4, h - 4, k - 1)
}
//== signature
method gild_cells(w: i64, h: i64, k: i64) returns (result: i64)
  requires w >= 3
  requires h >= 3
  requires w <= 100
  requires h <= 100
  requires k >= 1
  requires k <= tdiv((if w <= h then w else h) + 1, 4)
  requires w - 4 * k >= 3
  requires h - 4 * k >= 3
  ensures result == compute_sum(w, h, k)
//== solution
method gild_cells(w: i64, h: i64, k: i64) returns (result: i64)
  requires w >= 3
  requires h >= 3
  requires w <= 100
  requires h <= 100
  requires k >= 1
  requires k <= tdiv((if w <= h then w else h) + 1, 4)
  requires w - 4 * k >= 3
  requires h - 4 * k >= 3
  ensures result == compute_sum(w, h, k)
{
  var sum: int := 0;
  var cw: int := w;
  var ch: int := h;
  var remaining: int := k;
  while remaining > 0
    invariant 0 <= remaining <= k
    invariant cw == w - 4 * (k - remaining)
    invariant ch == h - 4 * (k - remaining)
    invariant cw >= 3 && ch >= 3
    invariant 0 <= sum <= 400 * (k - remaining)
    invariant sum + compute_sum(cw, ch, remaining) == compute_sum(w, h, k)
    decreases remaining
  {
    sum := sum + (cw * 2 + (ch - 2) * 2);
    cw := cw - 4;
    ch := ch - 4;
    remaining := remaining - 1;
  }
  result := sum;
}
