//== preamble
ghost predicate valid_input(n: int)
{
  n >= 1
}

ghost function total_cubes_for_height(h: int): int
  requires h >= 1
{
  h * (h + 1) * (h + 2) / 6
}

ghost predicate valid_pyramid_height(n: int, h: int)
{
  (valid_input(n) && h >= 1) && (total_cubes_for_height(h) <= n && total_cubes_for_height(h + 1) > n)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 1000000000000000
  ensures result >= 1
  ensures valid_pyramid_height(n, result)
//== solution
lemma step(h: int)
  ensures h * (h + 1) * (h + 2) + 3 * ((h + 1) * (h + 2)) == (h + 1) * (h + 2) * (h + 3)
{
  var p := (h + 1) * (h + 2);
  assert h * (h + 1) * (h + 2) == h * p;
  assert (h + 1) * (h + 2) * (h + 3) == p * (h + 3);
  assert h * p + 3 * p == (h + 3) * p;
}

lemma next_step(h: int)
  ensures (h + 1) * (h + 2) + 2 * (h + 2) == (h + 2) * (h + 3)
{
}

method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 1000000000000000
  ensures result >= 1
  ensures valid_pyramid_height(n, result)
{
  var h: int := 1;
  var total: int := 1;
  var next: int := 3;
  while next <= n - total
    invariant 1 <= h <= n
    invariant 6 * total == h * (h + 1) * (h + 2)
    invariant 2 * next == (h + 1) * (h + 2)
    invariant 1 <= total <= n
    invariant h + 1 <= next
    decreases n - total
  {
    step(h);
    next_step(h);
    total := total + next;
    h := h + 1;
    next := next + (h + 1);
  }
  step(h);
  assert total_cubes_for_height(h) == total;
  assert total_cubes_for_height(h + 1) == total + next;
  result := h;
}
