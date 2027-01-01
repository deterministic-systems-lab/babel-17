//== preamble
ghost function sum_of_digits(n: int): int
  requires n >= 0
  decreases n
{
  if n < 10 then n else n % 10 + sum_of_digits(n / 10)
}

ghost predicate is_snuke(n: int)
  requires n >= 1
{
  forall m: int :: n < m && m <= 10 * n + 9 ==> n * sum_of_digits(m) <= m * sum_of_digits(n)
}

ghost predicate valid_output(result: seq<int>, k: int)
{
  |result| == k
  && ((forall i: int :: 0 <= i && i < k ==> result[i] > 0)
  && ((forall i: int :: 0 <= i && i < k - 1 ==> result[i] < result[i + 1])
  && ((k >= 1 ==> result[0] == 1)
  && ((k >= 2 ==> result[1] == 2)
  && ((k >= 3 ==> result[2] == 3)
  && ((k >= 4 ==> result[3] == 4)
  && ((k >= 5 ==> result[4] == 5)
  && ((k >= 6 ==> result[5] == 6)
  && ((k >= 7 ==> result[6] == 7)
  && ((k >= 8 ==> result[7] == 8)
  && ((k >= 9 ==> result[8] == 9)
  && (k >= 10 ==> result[9] == 19))))))))))))
}
//== signature
method solve(k: i64) returns (result: vec<i64>)
  requires k >= 1
  requires k <= 15
  ensures valid_output(result, k)
  ensures forall i: int :: 0 <= i && i < k ==> is_snuke(result[i])
  ensures forall m: int :: 1 <= m && m <= result[k - 1] ==> (is_snuke(m) ==> m in result)
//== solution
lemma mul_le(a: int, b: int, c: int)
  requires a <= b
  requires c >= 0
  ensures a * c <= b * c
{
  assert b * c - a * c == (b - a) * c;
}

lemma sd_le_self(x: int)
  requires x >= 0
  ensures 0 <= sum_of_digits(x) <= x
  decreases x
{
  if x >= 10 {
    sd_le_self(x / 10);
  }
}

// 1 to 9 are Snuke numbers: n * S(m) <= n * m = m * S(n)
lemma small_snuke(n: int)
  requires 1 <= n <= 9
  ensures is_snuke(n)
{
  assert sum_of_digits(n) == n;
  forall m: int | n < m && m <= 10 * n + 9
    ensures n * sum_of_digits(m) <= m * sum_of_digits(n)
  {
    sd_le_self(m);
    mul_le(sum_of_digits(m), m, n);
  }
}

// m * (9 + d) - n * (r + q) = 9 * (9q - dr) >= 0, and sq <= q
lemma d9_arith(d: int, q: int, r: int, sq: int)
  requires 1 <= d <= 9
  requires q >= d + 1
  requires 0 <= r <= 9
  requires 0 <= sq <= q
  ensures (10 * d + 9) * (r + sq) <= (10 * q + r) * (9 + d)
{
  var n := 10 * d + 9;
  mul_le(sq, q, n);
  mul_le(r, 9, d);
  assert n * (r + sq) == n * r + sq * n;
  assert n * (r + q) == n * r + q * n;
  assert (10 * q + r) * (9 + d) == 90 * q + 10 * (q * d) + 9 * r + r * d;
  assert n * r + q * n == 10 * (r * d) + 9 * r + 10 * (q * d) + 9 * q;
  assert q * d >= 0;
}

// 10d + 9 is a Snuke number for d from 1 to 9: m = 10q + r with q > d, and S(m) <= r + q
lemma d9_snuke(d: int)
  requires 1 <= d <= 9
  ensures is_snuke(10 * d + 9)
{
  var n := 10 * d + 9;
  assert n % 10 == 9 && n / 10 == d;
  assert sum_of_digits(n) == 9 + d;
  forall m: int | n < m && m <= 10 * n + 9
    ensures n * sum_of_digits(m) <= m * sum_of_digits(n)
  {
    var q, r := m / 10, m % 10;
    assert m == 10 * q + r && 0 <= r <= 9;
    assert q >= d + 1;
    assert sum_of_digits(m) == r + sum_of_digits(q);
    sd_le_self(q);
    d9_arith(d, q, r, sum_of_digits(q));
  }
}

// 10d + r, r below 9, isn't: 10d + 9 breaks it, as m * (9 + d) - w * (r + d) = 9d * (9 - r) > 0
lemma not_snuke(m: int)
  requires 10 <= m <= 99
  requires m % 10 != 9
  ensures !is_snuke(m)
{
  var d, r := m / 10, m % 10;
  var w := 10 * d + 9;
  assert m == 10 * d + r && 1 <= d <= 9 && 0 <= r <= 8;
  assert w % 10 == 9 && w / 10 == d;
  assert sum_of_digits(m) == r + d;
  assert sum_of_digits(w) == 9 + d;
  mul_le(1, 9 - r, d);
  assert m * (9 + d) - w * (r + d) == 9 * (d * (9 - r));
  assert m < w <= 10 * m + 9;
  assert !(m * sum_of_digits(w) <= w * sum_of_digits(m));
}

function elem(i: int): int
{
  if i < 9 then i + 1 else 10 * (i - 8) + 9
}

method solve(k: i64) returns (result: vec<i64>)
  requires k >= 1
  requires k <= 15
  ensures valid_output(result, k)
  ensures forall i: int :: 0 <= i && i < k ==> is_snuke(result[i])
  ensures forall m: int :: 1 <= m && m <= result[k - 1] ==> (is_snuke(m) ==> m in result)
{
  var r: seq<i64> := [];
  var i := 0;
  while i < k
    invariant 0 <= i <= k
    invariant |r| == i
    invariant forall j: int :: 0 <= j < i ==> r[j] == elem(j)
    decreases k - i
  {
    r := r + [elem(i)];
    i := i + 1;
  }
  assert valid_output(r, k);
  forall j: int | 0 <= j && j < k
    ensures is_snuke(r[j])
  {
    if j < 9 {
      small_snuke(j + 1);
    } else {
      d9_snuke(j - 8);
    }
  }
  forall m: int | 1 <= m && m <= r[k - 1] && is_snuke(m)
    ensures m in r
  {
    if m <= 9 {
      assert r[m - 1] == m;
    } else if m % 10 != 9 {
      not_snuke(m);
    } else {
      var d := m / 10;
      assert r[d + 8] == m;
    }
  }
  result := r;
}
