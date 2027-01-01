//== preamble
ghost function apply_operations(start: int, operations: seq<bool>, k: int): int
  requires k >= 1
  requires start >= 1
  decreases |operations|
{
  if |operations| == 0
  then start
  else if operations[0]
  then apply_operations(start * 2, operations[1..], k)
  else apply_operations(start + k, operations[1..], k)
}
//== signature
method solve(n: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires n <= 15
  requires k >= 1
  ensures result >= 1
  ensures forall ops: seq<bool> :: |ops| == n ==> result <= apply_operations(1, ops, k)
  ensures exists ops: seq<bool> :: |ops| == n && apply_operations(1, ops, k) == result
//== solution
ghost function step(x: int, k: int): int
{
  if x <= k then x * 2 else x + k
}

ghost function greedy(x: int, m: int, k: int): int
  requires m >= 0
  decreases m
{
  if m == 0 then x else greedy(step(x, k), m - 1, k)
}

ghost function greedy_ops(x: int, m: int, k: int): seq<bool>
  requires m >= 0
  decreases m
{
  if m == 0 then [] else [x <= k] + greedy_ops(step(x, k), m - 1, k)
}

ghost function pow2(i: int): int
  requires i >= 0
  decreases i
{
  if i == 0 then 1 else 2 * pow2(i - 1)
}

lemma greedy_mono(x: int, y: int, m: int, k: int)
  requires x <= y
  requires m >= 0
  ensures greedy(x, m, k) <= greedy(y, m, k)
  decreases m
{
  if m > 0 {
    greedy_mono(step(x, k), step(y, k), m - 1, k);
  }
}

lemma lower(x: int, ops: seq<bool>, k: int)
  requires x >= 1
  requires k >= 1
  ensures apply_operations(x, ops, k) >= greedy(x, |ops|, k)
  decreases |ops|
{
  if |ops| > 0 {
    var y := if ops[0] then x * 2 else x + k;
    assert apply_operations(x, ops, k) == apply_operations(y, ops[1..], k);
    lower(y, ops[1..], k);
    greedy_mono(step(x, k), y, |ops| - 1, k);
  }
}

lemma witness_ops(x: int, m: int, k: int)
  requires x >= 1
  requires k >= 1
  requires m >= 0
  ensures |greedy_ops(x, m, k)| == m
  ensures apply_operations(x, greedy_ops(x, m, k), k) == greedy(x, m, k)
  decreases m
{
  if m > 0 {
    witness_ops(step(x, k), m - 1, k);
    var w := greedy_ops(x, m, k);
    assert w[0] == (x <= k);
    assert w[1..] == greedy_ops(step(x, k), m - 1, k);
  }
}

lemma pow2_mono(i: int, j: int)
  requires 0 <= i <= j
  ensures 1 <= pow2(i) <= pow2(j)
  decreases j
{
  if j > i {
    pow2_mono(i, j - 1);
  } else if i > 0 {
    pow2_mono(i - 1, i - 1);
  }
}

lemma pow2_15()
  ensures pow2(15) == 32768
{
  assert pow2(0) == 1;
  assert pow2(1) == 2;
  assert pow2(2) == 4;
  assert pow2(3) == 8;
  assert pow2(4) == 16;
  assert pow2(5) == 32;
  assert pow2(6) == 64;
  assert pow2(7) == 128;
  assert pow2(8) == 256;
  assert pow2(9) == 512;
  assert pow2(10) == 1024;
  assert pow2(11) == 2048;
  assert pow2(12) == 4096;
  assert pow2(13) == 8192;
  assert pow2(14) == 16384;
}

method solve(n: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires n <= 15
  requires k >= 1
  ensures result >= 1
  ensures forall ops: seq<bool> :: |ops| == n ==> result <= apply_operations(1, ops, k)
  ensures exists ops: seq<bool> :: |ops| == n && apply_operations(1, ops, k) == result
{
  var x: int := 1;
  var i: int := 0;
  while i < n
    invariant 0 <= i <= n
    invariant 1 <= x <= pow2(i)
    invariant greedy(x, n - i, k) == greedy(1, n, k)
    decreases n - i
  {
    assert greedy(x, n - i, k) == greedy(step(x, k), n - i - 1, k);
    if x <= k {
      x := x * 2;
    } else {
      x := x + k;
    }
    i := i + 1;
  }
  pow2_15();
  pow2_mono(n, 15);
  assert greedy(x, 0, k) == x;
  witness_ops(1, n, k);
  forall ops: seq<bool> | |ops| == n
    ensures x <= apply_operations(1, ops, k)
  {
    lower(1, ops, k);
  }
  ghost var w := greedy_ops(1, n, k);
  assert |w| == n && apply_operations(1, w, k) == x;
  result := x;
}
