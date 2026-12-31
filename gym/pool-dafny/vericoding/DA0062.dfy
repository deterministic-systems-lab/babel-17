//== preamble
ghost function vasya_eats_with_strategy(n: int, k: int): int
  requires n >= 0
  requires k >= 1
  decreases n
{
  if n <= 0
  then 0
  else
    (if n < k then n else k)
    + vasya_eats_with_strategy((n - (if n < k then n else k)) - (n - (if n < k then n else k)) / 10, k)
}

ghost predicate is_minimal_solution(n: int, k: int)
  requires n >= 1
  requires k >= 1
{
  vasya_eats_with_strategy(n, k) * 2 >= n && (k == 1 || vasya_eats_with_strategy(n, k - 1) * 2 < n)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 1
  ensures 1 <= result
  ensures result <= n
  ensures is_minimal_solution(n, result)
//== solution
lemma unfold_small(n: int, k: int)
  requires n > 0 && n < k
  ensures vasya_eats_with_strategy(n, k) == n
{
  assert vasya_eats_with_strategy(0, k) == 0;
}

lemma unfold_big(n: int, k: int)
  requires k >= 1 && n >= k
  ensures vasya_eats_with_strategy(n, k) == k + vasya_eats_with_strategy((n - k) - (n - k) / 10, k)
{
}

method eats(n: int, k: int) returns (e: int)
  requires n >= 1 && k >= 1
  ensures e == vasya_eats_with_strategy(n, k)
  ensures 0 <= e <= n
{
  e := 0;
  var r := n;
  while r > 0
    invariant r >= 0 && e >= 0
    invariant e + r <= n
    invariant e + vasya_eats_with_strategy(r, k) == vasya_eats_with_strategy(n, k)
    decreases r
  {
    if r < k {
      unfold_small(r, k);
      e := e + r;
      r := 0;
    } else {
      unfold_big(r, k);
      var x := r - k;
      e := e + k;
      r := x - x / 10;
    }
  }
  assert vasya_eats_with_strategy(r, k) == 0;
}

method solve(n: i64) returns (result: i64)
  requires n >= 1
  ensures 1 <= result
  ensures result <= n
  ensures is_minimal_solution(n, result)
{
  assert vasya_eats_with_strategy(0, n) == 0;
  assert vasya_eats_with_strategy(n, n) == n;
  var lo := 1;
  var hi := n as int;
  while lo < hi
    invariant 1 <= lo <= hi <= n
    invariant vasya_eats_with_strategy(n, hi) * 2 >= n
    invariant lo == 1 || vasya_eats_with_strategy(n, lo - 1) * 2 < n
    decreases hi - lo
  {
    var mid := lo + (hi - lo) / 2;
    var e := eats(n, mid);
    if e >= n - e {
      hi := mid;
    } else {
      lo := mid + 1;
    }
  }
  result := lo;
}
