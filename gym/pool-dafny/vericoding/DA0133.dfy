//== preamble
ghost function triangular_number(m: int): int
  requires m >= 0
{
  m * (m + 1) / 2
}

ghost predicate valid_input(n: int)
{
  n >= 1
}

ghost predicate valid_result(n: int, result: int)
  requires valid_input(n)
{
  result >= 1 && result <= n
}
//== signature
method solve(n: i64) returns (result: i64)
  requires valid_input(n)
  requires n <= 800000
  ensures valid_result(n, result)
  ensures exists m: int :: (0 <= m && m < n) && ((triangular_number(m) < n && n <= triangular_number(m + 1)) && result == n - triangular_number(m))
//== solution
lemma tri_step(m: int)
  requires m >= 0
  ensures triangular_number(m + 1) == triangular_number(m) + (m + 1)
  ensures triangular_number(m) >= m
{
  assert (m + 1) * (m + 2) == m * (m + 1) + 2 * (m + 1);
  assert m * (m + 1) >= 2 * m by {
    if m >= 1 {
      assert m * (m + 1) == m * m + m;
      assert m * m >= m;
    }
  }
}

method solve(n: i64) returns (result: i64)
  requires valid_input(n)
  requires n <= 800000
  ensures valid_result(n, result)
  ensures exists m: int :: (0 <= m && m < n) && ((triangular_number(m) < n && n <= triangular_number(m + 1)) && result == n - triangular_number(m))
{
  var rem: int := n;
  var b: int := 1;
  assert triangular_number(0) == 0;
  while rem > b
    invariant 1 <= b && 1 <= rem
    invariant b <= n
    invariant triangular_number(b - 1) + rem == n
    decreases rem
  {
    tri_step(b - 1);
    tri_step(b);
    rem := rem - b;
    b := b + 1;
  }
  tri_step(b - 1);
  assert (0 <= b - 1 && b - 1 < n) && ((triangular_number(b - 1) < n && n <= triangular_number(b)) && rem == n - triangular_number(b - 1));
  result := rem;
}
