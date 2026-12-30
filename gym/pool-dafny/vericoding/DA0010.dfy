//== preamble
ghost function total_glasses(n: int): int
{
  n * (n + 1) / 2
}

ghost predicate valid_result(result: int, n: int, t: int)
{
  result >= 0 && result <= total_glasses(n)
}

ghost predicate correct_for_edge_cases(result: int, n: int, t: int)
{
  ((t == 0 ==> result == 0) && (n == 1 && t >= 1 ==> result == 1))
  && ((n == 1 && t == 0 ==> result == 0) && (t >= 1 && n > 1 ==> result >= 1))
}

ghost function pow2(i: int): int
  requires i >= 0
  decreases i
{
  if i == 0 then 1 else 2 * pow2(i - 1)
}

ghost function spill(r: seq<int>, j: int, cap: int): int
{
  if (0 <= j && j < |r|) && r[j] > cap then r[j] - cap else 0
}

ghost function next_level(r: seq<int>, cap: int): seq<int>
{
  seq(|r| + 1, j => spill(r, j - 1, cap) + spill(r, j, cap))
}

ghost function inflow(t: int, i: int): seq<int>
  requires i >= 0
  decreases i
{
  if i == 0 then [t] else next_level(inflow(t, i - 1), pow2(i - 1))
}

ghost function full_in(r: seq<int>, cap: int, k: int): int
  requires 0 <= k && k <= |r|
  decreases k
{
  if k == 0 then 0 else full_in(r, cap, k - 1) + (if r[k - 1] >= cap then 1 else 0)
}

ghost function full_glasses(t: int, k: int): int
  requires k >= 0
  decreases k
{
  if k == 0
  then 0
  else full_glasses(t, k - 1) + full_in(inflow(t, k - 1), pow2(k - 1), |inflow(t, k - 1)|)
}
//== signature
method solve(n: i64, t: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 10
  requires 0 <= t
  requires t <= 10000
  ensures valid_result(result, n, t)
  ensures correct_for_edge_cases(result, n, t)
  ensures result == full_glasses(t, n)
//== solution
function spill_at(r: seq<int>, j: int, cap: int): int
  ensures spill_at(r, j, cap) == spill(r, j, cap)
{
  if (0 <= j && j < |r|) && r[j] > cap then r[j] - cap else 0
}

function next_row(r: seq<int>, cap: int): seq<int>
  ensures next_row(r, cap) == next_level(r, cap)
{
  seq(|r| + 1, j => spill_at(r, j - 1, cap) + spill_at(r, j, cap))
}

lemma step(t: int, i: int, row: seq<int>)
  requires i >= 0
  requires row == inflow(t, i)
  ensures inflow(t, i + 1) == next_level(row, pow2(i))
  ensures full_glasses(t, i + 1) == full_glasses(t, i) + full_in(row, pow2(i), |row|)
  ensures pow2(i + 1) == 2 * pow2(i)
{
}

lemma tri_step(i: int, total: int, c: int)
  requires 2 * total <= i * (i + 1)
  requires c <= i + 1
  ensures 2 * (total + c) <= (i + 1) * (i + 1 + 1)
{
  assert (i + 1) * (i + 2) == i * (i + 1) + 2 * (i + 1);
}

lemma tri_final(total: int, n: int)
  requires 2 * total <= n * (n + 1)
  ensures total <= total_glasses(n)
{
  var p := n * (n + 1);
  assert total <= p / 2;
}

lemma zeros_next(row: seq<int>, cap: int)
  requires cap >= 0
  requires forall j: int :: 0 <= j < |row| ==> row[j] == 0
  ensures forall j: int :: 0 <= j < |next_level(row, cap)| ==> next_level(row, cap)[j] == 0
{
}

method count_full(row: seq<int>, cap: int) returns (c: int)
  ensures c == full_in(row, cap, |row|)
  ensures 0 <= c <= |row|
  ensures cap >= 1 && (forall j: int :: 0 <= j < |row| ==> row[j] == 0) ==> c == 0
  ensures |row| >= 1 && row[0] >= cap ==> c >= 1
{
  c := 0;
  var j := 0;
  while j < |row|
    invariant 0 <= j <= |row|
    invariant c == full_in(row, cap, j)
    invariant 0 <= c <= j
    invariant cap >= 1 && (forall k: int :: 0 <= k < |row| ==> row[k] == 0) ==> c == 0
    invariant j >= 1 && row[0] >= cap ==> c >= 1
  {
    if row[j] >= cap {
      c := c + 1;
    }
    j := j + 1;
  }
}

method solve(n: i64, t: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 10
  requires 0 <= t
  requires t <= 10000
  ensures valid_result(result, n, t)
  ensures correct_for_edge_cases(result, n, t)
  ensures result == full_glasses(t, n)
{
  var row: seq<int> := [t];
  var cap: int := 1;
  var total: int := 0;
  var i: int := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |row| == i + 1
    invariant inflow(t, i) == row
    invariant cap == pow2(i)
    invariant cap >= 1
    invariant t == 0 ==> forall j: int :: 0 <= j < |row| ==> row[j] == 0
    invariant total == full_glasses(t, i)
    invariant 0 <= total && 2 * total <= i * (i + 1)
    invariant t == 0 ==> total == 0
    invariant t >= 1 && i >= 1 ==> total >= 1
  {
    var c := count_full(row, cap);
    step(t, i, row);
    tri_step(i, total, c);
    if t == 0 {
      zeros_next(row, cap);
    }
    total := total + c;
    row := next_row(row, cap);
    cap := 2 * cap;
    i := i + 1;
  }
  tri_final(total, n);
  result := total;
}
