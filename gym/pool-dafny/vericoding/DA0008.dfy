//== preamble
ghost function count_less_value(n: int, m: int, target: int): int
  requires (n >= 0 && m >= 1) && target >= 1
  decreases n
{
  if n == 0
  then 0
  else (if (if (target - 1) / n > m then m else (target - 1) / n) >= 1
        then (if (target - 1) / n > m then m else (target - 1) / n)
        else 0)
       + count_less_value(n - 1, m, target)
}

ghost function count_less_or_equal_value(n: int, m: int, target: int): int
  requires (n >= 1 && m >= 1) && target >= 0
{
  if target <= 0
  then 0
  else if target >= n * m then n * m else count_less_value(n, m, target + 1)
}
//== signature
method solve(n: i64, m: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires n <= 998
  requires m >= 1
  requires m <= 500000
  requires k >= 1
  requires k <= n * m
  ensures 1 <= result
  ensures result <= n * m
  ensures count_less_or_equal_value(n, m, result) >= k
  ensures result == 1 || count_less_or_equal_value(n, m, result - 1) < k
//== solution
method count_le(n: int, m: int, x: int) returns (c: int)
  requires n >= 1
  requires m >= 1
  requires x >= 0
  ensures c == count_less_or_equal_value(n, m, x)
{
  if x <= 0 {
    return 0;
  }
  if x >= n * m {
    return n * m;
  }
  var t := x + 1;
  var acc := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant acc == count_less_value(i, m, t)
    decreases n - i
  {
    var r := i + 1;
    var q := (t - 1) / r;
    var actual := if q > m then m else q;
    var contrib := if actual >= 1 then actual else 0;
    assert count_less_value(r, m, t) == contrib + count_less_value(i, m, t);
    acc := acc + contrib;
    i := r;
  }
  return acc;
}

method solve(n: i64, m: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires n <= 998
  requires m >= 1
  requires m <= 500000
  requires k >= 1
  requires k <= n * m
  ensures 1 <= result
  ensures result <= n * m
  ensures count_less_or_equal_value(n, m, result) >= k
  ensures result == 1 || count_less_or_equal_value(n, m, result - 1) < k
{
  assert n * m <= 998 * m;
  var nm := n * m;
  var lo := 1;
  var hi := nm;
  while lo < hi
    invariant 1 <= lo <= hi <= nm
    invariant count_less_or_equal_value(n, m, lo - 1) < k
    invariant count_less_or_equal_value(n, m, hi) >= k
    decreases hi - lo
  {
    var mid := lo + (hi - lo) / 2;
    var c := count_le(n, m, mid);
    if c < k {
      lo := mid + 1;
    } else {
      hi := mid;
    }
  }
  result := lo;
}
