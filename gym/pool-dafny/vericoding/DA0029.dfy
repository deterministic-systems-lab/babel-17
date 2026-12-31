//== preamble
ghost function min(a: int, b: int): int
{
  if a <= b then a else b
}

ghost function compute_inversions(n: int, k: int, iterations: int): int
  requires (n >= 1 && k >= 0) && iterations >= 0
  requires iterations <= min(k, n / 2)
  decreases iterations
{
  if iterations == 0 then 0
  else compute_inversions(n, k, iterations - 1) + (n - 2 * (iterations - 1) - 1) + (n - 2 * (iterations - 1) - 2)
}

ghost function sum_inversions_formula(n: int, iterations: int): int
  requires n >= 1 && iterations >= 0
  requires iterations <= n / 2
  decreases iterations
{
  if iterations == 0 then 0
  else sum_inversions_formula(n, iterations - 1) + (n - 2 * (iterations - 1) - 1) + (n - 2 * (iterations - 1) - 2)
}

ghost function sum_of_consecutive_pairs(n: int, k: int): int
  requires (n >= 1 && k >= 0) && k < n / 2
{
  if k == 0 then 0 else sum_inversions_formula(n, k)
}
//== signature
method solve(n: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires k >= 0
  requires n <= 1990
  ensures result >= 0
  ensures result == compute_inversions(n, k, min(k, n / 2))
  ensures result == sum_inversions_formula(n, min(k, n / 2))
  ensures k >= n / 2 ==> result == n * (n - 1) / 2
  ensures k < n / 2 ==> result == sum_of_consecutive_pairs(n, k)
//== solution
lemma closed_form(n: int, i: int)
  requires n >= 1 && i >= 0 && i <= n / 2
  ensures sum_inversions_formula(n, i) == i * (2 * n - 2 * i - 1)
  decreases i
{
  if i > 0 {
    closed_form(n, i - 1);
    calc {
      (i - 1) * (2 * n - 2 * (i - 1) - 1) + (2 * n - 4 * i + 1);
      (i - 1) * (2 * n - 2 * i + 1) + (2 * n - 4 * i + 1);
      i * (2 * n - 2 * i + 1) - (2 * n - 2 * i + 1) + (2 * n - 4 * i + 1);
      i * (2 * n - 2 * i + 1) - 2 * i;
      i * (2 * n - 2 * i - 1);
    }
  }
}

lemma all_pairs(n: int)
  requires n >= 1
  ensures sum_inversions_formula(n, n / 2) == n * (n - 1) / 2
{
  var h := n / 2;
  closed_form(n, h);
  var x := h * (2 * n - 2 * h - 1);
  if n == 2 * h {
    assert n * (n - 1) == 2 * h * (2 * h - 1);
    assert x == h * (2 * h - 1);
  } else {
    assert n == 2 * h + 1;
    assert n * (n - 1) == (2 * h + 1) * (2 * h);
    assert x == h * (2 * h + 1);
    assert (2 * h + 1) * (2 * h) == 2 * (h * (2 * h + 1));
  }
  assert n * (n - 1) == 2 * x;
}

method solve(n: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires k >= 0
  requires n <= 1990
  ensures result >= 0
  ensures result == compute_inversions(n, k, min(k, n / 2))
  ensures result == sum_inversions_formula(n, min(k, n / 2))
  ensures k >= n / 2 ==> result == n * (n - 1) / 2
  ensures k < n / 2 ==> result == sum_of_consecutive_pairs(n, k)
{
  var half := n / 2;
  var iterations := if k <= half then k else half;
  assert iterations == min(k, n / 2);
  var sum := 0;
  var i := 0;
  while i < iterations
    invariant 0 <= i <= iterations
    invariant sum == compute_inversions(n, k, i)
    invariant sum == sum_inversions_formula(n, i)
    invariant 0 <= sum <= 4000 * i
  {
    sum := sum + (n - 2 * i - 1) + (n - 2 * i - 2);
    i := i + 1;
  }
  if k >= half {
    all_pairs(n);
  }
  result := sum;
}
