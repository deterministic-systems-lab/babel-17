//== preamble
ghost function sum_range(s: seq<int>, start: int, end: int): int
  requires (0 <= start && start <= end) && end <= |s|
  decreases end - start
{
  if start == end then 0 else s[start] + sum_range(s, start + 1, end)
}
//== signature
method solve(years: vec<i64>, n: i64) returns (result: i64)
  requires n > 0
  requires |years| == n
  requires forall i: int :: 0 <= i && i < n ==> in_i64(sum_range(years, 0, i) + years[i])
  ensures result * n <= sum_range(years, 0, |years|)
  ensures sum_range(years, 0, |years|) < (result + 1) * n
//== solution
lemma sum_range_append(s: seq<int>, start: int, end: int)
  requires 0 <= start <= end < |s|
  ensures sum_range(s, start, end + 1) == sum_range(s, start, end) + s[end]
  decreases end - start
{
  if start < end {
    sum_range_append(s, start + 1, end);
  }
}

lemma mul_grows(a: int, n: int)
  requires n >= 1
  ensures a >= 0 ==> a * n >= a
  ensures a <= 0 ==> a * n <= a
{
  assert a * n == a + a * (n - 1);
}

lemma div_bounds(s: int, n: int)
  requires n > 0
  ensures (s / n) * n <= s < (s / n + 1) * n
  ensures s >= 0 ==> 0 <= s / n <= s
  ensures s < 0 ==> s <= s / n < 0
{
  var q, r := s / n, s % n;
  assert s == n * q + r && 0 <= r < n;
  assert q * n == n * q;
  assert (q + 1) * n == q * n + n;
  mul_grows(q, n);
  mul_grows(q + 1, n);
}

method solve(years: vec<i64>, n: i64) returns (result: i64)
  requires n > 0
  requires |years| == n
  requires forall i: int :: 0 <= i && i < n ==> in_i64(sum_range(years, 0, i) + years[i])
  ensures result * n <= sum_range(years, 0, |years|)
  ensures sum_range(years, 0, |years|) < (result + 1) * n
{
  var s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s == sum_range(years, 0, i)
    decreases n - i
  {
    sum_range_append(years, 0, i);
    s := s + years[i];
    i := i + 1;
  }
  sum_range_append(years, 0, n - 1);
  assert in_i64(sum_range(years, 0, n - 1) + years[n - 1]);
  div_bounds(s, n);
  result := s / n;
}
