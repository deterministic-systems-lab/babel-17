//== preamble
ghost function binomial(n: int, k: int): int
  requires 0 <= k && k <= n
  decreases n
{
  if k == 0 || k == n then 1 else if k == 1 then n else binomial(n - 1, k - 1) + binomial(n - 1, k)
}
//== signature
method get_row(k: i64) returns (result: vec<i64>)
  requires 0 <= k
  requires k <= 33
  ensures |result| == k + 1
  ensures forall i: int :: (0 <= i && i < |result|) ==> result[i] == binomial(k, i)
  ensures forall i: int :: (0 <= i && i < |result|) ==> result[i] > 0
//== solution
ghost function pow2(n: int): int
  requires n >= 0
  decreases n
{
  if n == 0 then 1 else 2 * pow2(n - 1)
}

lemma pow2_ge(n: int)
  requires n >= 0
  ensures pow2(n) >= 1 && pow2(n) >= n
  decreases n
{
  if n > 0 {
    pow2_ge(n - 1);
  }
}

lemma pow2_mono(a: int, b: int)
  requires 0 <= a <= b
  ensures pow2(a) <= pow2(b)
  decreases b - a
{
  if a < b {
    pow2_mono(a, b - 1);
    pow2_ge(b - 1);
  }
}

lemma pow2_add(a: int, b: int)
  requires a >= 0 && b >= 0
  ensures pow2(a + b) == pow2(a) * pow2(b)
  decreases a
{
  if a > 0 {
    pow2_add(a - 1, b);
    var p, q := pow2(a - 1), pow2(b);
    assert pow2(a + b) == 2 * pow2((a - 1) + b);
    assert (2 * p) * q == 2 * (p * q);
  }
}

lemma pow2_le(n: int)
  requires 0 <= n <= 32
  ensures pow2(n) <= 4294967296
{
  assert pow2(1) == 2;
  pow2_add(1, 1);
  pow2_add(2, 2);
  pow2_add(4, 4);
  pow2_add(8, 8);
  pow2_add(16, 16);
  pow2_mono(n, 32);
}

lemma binom_le(n: int, j: int)
  requires 0 <= j <= n
  ensures 1 <= binomial(n, j) <= pow2(n)
  decreases n
{
  pow2_ge(n);
  if j != 0 && j != n && j != 1 {
    binom_le(n - 1, j - 1);
    binom_le(n - 1, j);
  }
}

lemma recurrence(n: int, j: int)
  requires 0 < j < n
  ensures binomial(n, j) == binomial(n - 1, j - 1) + binomial(n - 1, j)
{
  if j == 1 {
    assert binomial(n - 1, 0) == 1;
    assert binomial(n - 1, 1) == n - 1;
  }
}

method get_row(k: i64) returns (result: vec<i64>)
  requires 0 <= k
  requires k <= 33
  ensures |result| == k + 1
  ensures forall i: int :: (0 <= i && i < |result|) ==> result[i] == binomial(k, i)
  ensures forall i: int :: (0 <= i && i < |result|) ==> result[i] > 0
{
  var prev: seq<i64> := [1];
  var row := 1;
  while row <= k
    invariant 1 <= row <= k + 1
    invariant |prev| == row
    invariant forall i: int :: 0 <= i < row ==> prev[i] == binomial(row - 1, i)
    decreases k + 1 - row
  {
    forall i {:trigger binomial(row - 1, i)} | 0 <= i < row
      ensures 1 <= binomial(row - 1, i) <= pow2(row - 1)
    {
      binom_le(row - 1, i);
    }
    pow2_le(row - 1);
    forall j | 0 < j < row
      ensures binomial(row, j) == binomial(row - 1, j - 1) + binomial(row - 1, j)
    {
      recurrence(row, j);
    }
    var next: seq<i64> := seq(row + 1, j requires 0 <= j < row + 1 => if j == 0 || j == row then 1 else prev[j - 1] + prev[j]);
    prev := next;
    row := row + 1;
  }
  forall i | 0 <= i <= k
    ensures binomial(k, i) >= 1
  {
    binom_le(k, i);
  }
  result := prev;
}
