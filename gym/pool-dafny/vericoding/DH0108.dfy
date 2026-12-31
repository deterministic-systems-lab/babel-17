//== preamble
ghost function factorial(n: int): int
  requires n >= 0
  decreases n
{
  if n <= 1 then 1 else n * factorial(n - 1)
}

ghost function sum_range(n: int): int
  requires n >= 0
  decreases n
{
  if n == 0 then 0 else n + sum_range(n - 1)
}
//== signature
method f(n: i64) returns (result: vec<i64>)
  requires n >= 0
  requires forall i: int {:trigger factorial(i + 1)} {:trigger sum_range(i + 1)} :: (0 <= i && i < n) ==> in_i64(if (i + 1) % 2 == 0 then factorial(i + 1) else sum_range(i + 1))
  ensures |result| == n
  ensures forall i: int :: (0 <= i && i < n) ==> (if (i + 1) % 2 == 0 then result[i] == factorial(i + 1) else result[i] == sum_range(i + 1))
  ensures forall i: int :: (0 <= i && i < |result|) ==> result[i] >= 0
//== solution
lemma fact_pos(m: int)
  requires m >= 0
  ensures factorial(m) >= 1
  decreases m
{
  if m > 1 {
    fact_pos(m - 1);
  }
}

lemma fact_step(k: int)
  requires k >= 1
  ensures factorial(k) == factorial(k - 1) * k
{
}

lemma sum_nonneg(m: int)
  requires m >= 0
  ensures sum_range(m) >= 0
  decreases m
{
  if m > 0 {
    sum_nonneg(m - 1);
  }
}

method f(n: i64) returns (result: vec<i64>)
  requires n >= 0
  requires forall i: int {:trigger factorial(i + 1)} {:trigger sum_range(i + 1)} :: (0 <= i && i < n) ==> in_i64(if (i + 1) % 2 == 0 then factorial(i + 1) else sum_range(i + 1))
  ensures |result| == n
  ensures forall i: int :: (0 <= i && i < n) ==> (if (i + 1) % 2 == 0 then result[i] == factorial(i + 1) else result[i] == sum_range(i + 1))
  ensures forall i: int :: (0 <= i && i < |result|) ==> result[i] >= 0
{
  // fact and sum are factorial(i) and sum_range(i), computed as ints
  var r: seq<i64> := [];
  var fact: int := 1;
  var sum: int := 0;
  var i: int := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |r| == i
    invariant fact == factorial(i) && sum == sum_range(i)
    invariant forall j: int :: (0 <= j && j < i) ==> (if (j + 1) % 2 == 0 then r[j] == factorial(j + 1) else r[j] == sum_range(j + 1))
    invariant forall j: int :: (0 <= j && j < i) ==> r[j] >= 0
    decreases n - i
  {
    var k := i + 1;
    fact_step(k);
    fact := fact * k;
    sum := sum + k;
    fact_pos(k);
    sum_nonneg(k);
    var e := if k % 2 == 0 then fact else sum;
    assert e == (if (i + 1) % 2 == 0 then factorial(i + 1) else sum_range(i + 1));
    r := r + [e];
    i := k;
  }
  result := r;
}
