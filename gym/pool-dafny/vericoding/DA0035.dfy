//== preamble
ghost predicate valid_input(n: int, m: int, k: int)
{
  (((n >= 2 && m >= 2) && n % 2 == 0) && k >= 0) && k < n * m
}

ghost predicate valid_output(result: seq<int>, n: int, m: int)
{
  (((|result| == 2 && result[0] >= 1) && result[0] <= n) && result[1] >= 1) && result[1] <= m
}

ghost predicate correct_position(result: seq<int>, n: int, m: int, k: int)
  requires valid_input(n, m, k)
  requires |result| == 2
{
  if k < n then
    result[0] == k + 1 && result[1] == 1
  else
    ((result[0] == n - (k - n) / (m - 1))
     && ((n - (k - n) / (m - 1)) % 2 == 1 ==> result[1] == m - (k - n) % (m - 1)))
    && ((n - (k - n) / (m - 1)) % 2 == 0 ==> result[1] == 2 + (k - n) % (m - 1))
}
//== signature
method solve(n: i64, m: i64, k: i64) returns (result: vec<i64>)
  requires n >= 2
  requires n % 2 == 0
  requires m >= 2
  requires k >= 0
  requires k < n * m
  ensures valid_output(result, n, m)
  ensures correct_position(result, n, m, k)
//== solution
lemma row_bound(n: int, m: int, k: int)
  requires valid_input(n, m, k)
  requires k >= n
  ensures 0 <= (k - n) / (m - 1) < n
{
  var t, d := k - n, m - 1;
  var q := t / d;
  assert t == d * q + t % d && 0 <= t % d;
  assert n * m == n * d + n;
  if q >= n {
    assert d * q >= d * n;
    assert false;
  }
}

method solve(n: i64, m: i64, k: i64) returns (result: vec<i64>)
  requires n >= 2
  requires n % 2 == 0
  requires m >= 2
  requires k >= 0
  requires k < n * m
  ensures valid_output(result, n, m)
  ensures correct_position(result, n, m, k)
{
  if k < n {
    result := [k + 1, 1];
    return;
  }
  row_bound(n, m, k);
  var t := k - n;
  var q := t / (m - 1);
  var c := t % (m - 1);
  var r := n - q;
  if r % 2 == 1 {
    result := [r, m - c];
  } else {
    result := [r, 2 + c];
  }
}
