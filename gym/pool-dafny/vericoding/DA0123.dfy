//== preamble
ghost function alternating_sum(n: int): int
  requires n > 0
  decreases n
{
  if n == 1 then -1 else alternating_sum(n - 1) + (if n % 2 == 0 then n else -n)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n > 0
  requires n <= 999
  ensures result == alternating_sum(n)
  ensures n % 2 == 0 ==> result == n / 2
  ensures n % 2 != 0 ==> result == n / 2 - n
//== solution
lemma formula(n: int)
  requires n > 0
  ensures alternating_sum(n) == (if n % 2 == 0 then n / 2 else n / 2 - n)
  decreases n
{
  if n > 1 {
    formula(n - 1);
    var h := n / 2;
    if n % 2 == 0 {
      assert n == 2 * h;
      assert (n - 1) % 2 == 1 && (n - 1) / 2 == h - 1;
    } else {
      assert n == 2 * h + 1;
      assert (n - 1) % 2 == 0 && (n - 1) / 2 == h;
    }
  }
}

method solve(n: i64) returns (result: i64)
  requires n > 0
  requires n <= 999
  ensures result == alternating_sum(n)
  ensures n % 2 == 0 ==> result == n / 2
  ensures n % 2 != 0 ==> result == n / 2 - n
{
  formula(n);
  if n % 2 == 0 {
    return n / 2;
  } else {
    return n / 2 - n;
  }
}
