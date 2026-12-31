//== preamble
ghost predicate valid_input(n: int, k: int, powers: seq<int>)
{
  ((n > 0 && k > 0) && (k <= n && n % k == 0)) && |powers| == n
}

ghost predicate is_optimal_starting_task(result: int, n: int, k: int, powers: seq<int>)
  requires valid_input(n, k, powers)
{
  1 <= result && result <= k
}

ghost function told_off(powers: seq<int>, n: int, k: int, s: int, m: int): int
  requires n >= 1 && |powers| == n
  requires 1 <= s && s <= n
  requires k >= 1 && m >= 0
  decreases m
{
  if m == 0 then 0
  else told_off(powers, n, k, s, m - 1) + powers[((s - 1) + (m - 1) * k) % n]
}

ghost function total_power(powers: seq<int>, n: int, k: int, s: int): int
  requires n >= 1 && |powers| == n
  requires 1 <= s && s <= n
  requires k >= 1
{
  told_off(powers, n, k, s, n / k)
}
//== signature
method solve(powers: vec<i64>, n: i64, k: i64) returns (result: i64)
  requires |powers| == n
  requires n > 0
  requires k > 0
  requires k <= n
  requires n % k == 0
  requires forall s: int, j: int :: (1 <= s && s <= k) && (0 <= j && j < n / k) ==> in_i64(told_off(powers, n, k, s, j) + powers[((s - 1) + j * k) % n])
  ensures is_optimal_starting_task(result, n, k, powers)
  ensures forall s: int :: 1 <= s && s <= n ==> total_power(powers, n, k, result) <= total_power(powers, n, k, s)
//== solution
lemma mul_ge(a: int, b: int)
  requires a >= 1 && b >= 0
  ensures a * b >= b
  decreases a
{
  if a > 1 {
    mul_ge(a - 1, b);
    assert a * b == (a - 1) * b + b;
  }
}

lemma mod_unique(x: int, n: int, q: int, r: int)
  requires n >= 1 && x == n * q + r && 0 <= r < n
  ensures x % n == r
{
  var q2, r2 := x / n, x % n;
  assert x == n * q2 + r2 && 0 <= r2 < n;
  if q > q2 {
    mul_ge(q - q2, n);
    assert (q - q2) * n == n * q - n * q2;
    assert false;
  }
  if q < q2 {
    mul_ge(q2 - q, n);
    assert (q2 - q) * n == n * q2 - n * q;
    assert false;
  }
}

lemma div_exact(n: int, k: int)
  requires k >= 1 && n % k == 0
  ensures (n / k) * k == n
{
  assert n == k * (n / k) + n % k;
}

lemma rot(powers: seq<int>, n: int, k: int, s: int, m: int)
  requires n >= 1 && |powers| == n && k >= 1
  requires 1 <= s && s + k <= n && m >= 0
  ensures told_off(powers, n, k, s + k, m) + powers[s - 1] == told_off(powers, n, k, s, m + 1)
  decreases m
{
  if m == 0 {
    mod_unique(s - 1, n, 0, s - 1);
    assert (s - 1) + 0 * k == s - 1;
  } else {
    rot(powers, n, k, s, m - 1);
    assert ((s + k) - 1) + (m - 1) * k == (s - 1) + m * k;
  }
}

lemma shift(powers: seq<int>, n: int, k: int, s: int)
  requires n >= 1 && |powers| == n && k >= 1 && n % k == 0
  requires 1 <= s && s + k <= n
  ensures total_power(powers, n, k, s + k) == total_power(powers, n, k, s)
{
  var m := n / k;
  div_exact(n, k);
  assert m >= 0;
  rot(powers, n, k, s, m);
  mod_unique((s - 1) + m * k, n, 1, s - 1);
  assert told_off(powers, n, k, s, m + 1) == told_off(powers, n, k, s, m) + powers[s - 1];
}

lemma reduce(powers: seq<int>, n: int, k: int, t: int, best: int)
  requires n >= 1 && |powers| == n && k >= 1 && k <= n && n % k == 0
  requires 1 <= best <= k
  requires forall u: int :: 1 <= u <= k ==> total_power(powers, n, k, best) <= total_power(powers, n, k, u)
  requires 1 <= t <= n
  ensures total_power(powers, n, k, best) <= total_power(powers, n, k, t)
  decreases t
{
  if t > k {
    shift(powers, n, k, t - k);
    reduce(powers, n, k, t - k, best);
  }
}

method solve(powers: vec<i64>, n: i64, k: i64) returns (result: i64)
  requires |powers| == n
  requires n > 0
  requires k > 0
  requires k <= n
  requires n % k == 0
  requires forall s: int, j: int :: (1 <= s && s <= k) && (0 <= j && j < n / k) ==> in_i64(told_off(powers, n, k, s, j) + powers[((s - 1) + j * k) % n])
  ensures is_optimal_starting_task(result, n, k, powers)
  ensures forall s: int :: 1 <= s && s <= n ==> total_power(powers, n, k, result) <= total_power(powers, n, k, s)
{
  var m := n / k;
  var best := 1;
  var best_total := 0;
  var s := 1;
  while s <= k
    invariant 1 <= s <= k + 1
    invariant 1 <= best <= k
    invariant s > 1 ==> best < s && best_total == total_power(powers, n, k, best)
    invariant forall t: int :: 1 <= t < s ==> total_power(powers, n, k, best) <= total_power(powers, n, k, t)
    decreases k + 1 - s
  {
    var acc := 0;
    var j := 0;
    while j < m
      invariant 0 <= j <= m
      invariant acc == told_off(powers, n, k, s, j)
      decreases m - j
    {
      acc := acc + powers[((s - 1) + j * k) % n];
      j := j + 1;
    }
    if s == 1 || acc < best_total {
      best := s;
      best_total := acc;
    }
    s := s + 1;
  }
  forall t: int | 1 <= t <= n
    ensures total_power(powers, n, k, best) <= total_power(powers, n, k, t)
  {
    reduce(powers, n, k, t, best);
  }
  result := best;
}
