//== preamble
ghost predicate valid_input(n: int, k: int, requests: seq<int>)
{
  ((n >= 1 && k >= 1) && |requests| == n)
  && (forall i: int :: (0 <= i && i < |requests|) ==> (1 <= requests[i] && requests[i] <= n))
}

ghost predicate valid_solution(n: int, k: int, requests: seq<int>, cost: int)
{
  (valid_input(n, k, requests) && cost >= 0) && cost <= n
}

ghost function min2(a: int, b: int): int
{
  if a < b then a else b
}

lemma measure_step(x: int, k: int)
  requires x >= 1 && k >= 1
  ensures x * (k + 1) == (x - 1) * (k + 1) + (k + 1)
  ensures (x - 1) * (k + 1) >= 0
{
}

ghost function min_cost(requests: seq<int>, k: int, i: int, lib: seq<int>, j: int): int
  requires 0 <= i && i <= |requests|
  requires k >= 1
  requires 0 <= j && |lib| <= k
  requires j == 0 || j < |lib|
  decreases (|requests| - i) * (k + 1) + (k - j)
{
  if i == |requests| then 0
  else
  // a step the termination proof needs: the port's measure is nonlinear
  measure_step(|requests| - i, k);
  if requests[i] in lib then min_cost(requests, k, i + 1, lib, 0)
  else if |lib| < k then 1 + min_cost(requests, k, i + 1, lib + [requests[i]], 0)
  else if j + 1 < |lib|
  then min2(1 + min_cost(requests, k, i + 1, seq_update(lib, j, requests[i]), 0),
            min_cost(requests, k, i, lib, j + 1))
  else 1 + min_cost(requests, k, i + 1, seq_update(lib, j, requests[i]), 0)
}
//== signature
method solve(requests: vec<i64>, n: i64, k: i64) returns (cost: i64)
  requires n >= 1
  requires k >= 1
  requires |requests| == n
  requires forall i: int :: (0 <= i && i < |requests|) ==> (1 <= requests[i] && requests[i] <= n)
  ensures valid_solution(n, k, requests, cost)
  ensures cost == min_cost(requests, k, 0, [], 0)
//== solution
function best(requests: seq<int>, k: int, i: int, lib: seq<int>, j: int): int
  requires 0 <= i <= |requests|
  requires k >= 1
  requires 0 <= j && |lib| <= k
  requires j == 0 || j < |lib|
  decreases (|requests| - i) * (k + 1) + (k - j)
  ensures best(requests, k, i, lib, j) == min_cost(requests, k, i, lib, j)
  ensures 0 <= best(requests, k, i, lib, j) <= |requests| - i
{
  if i == |requests| then 0
  else
  measure_step(|requests| - i, k);
  if requests[i] in lib then best(requests, k, i + 1, lib, 0)
  else if |lib| < k then 1 + best(requests, k, i + 1, lib + [requests[i]], 0)
  else
    assert lib[j := requests[i]] == seq_update(lib, j, requests[i]);
    var c3 := 1 + best(requests, k, i + 1, lib[j := requests[i]], 0);
    if j + 1 < |lib|
    then
      var c4 := best(requests, k, i, lib, j + 1);
      if c3 < c4 then c3 else c4
    else c3
}

method solve(requests: vec<i64>, n: i64, k: i64) returns (cost: i64)
  requires n >= 1
  requires k >= 1
  requires |requests| == n
  requires forall i: int :: (0 <= i && i < |requests|) ==> (1 <= requests[i] && requests[i] <= n)
  ensures valid_solution(n, k, requests, cost)
  ensures cost == min_cost(requests, k, 0, [], 0)
{
  cost := best(requests, k, 0, [], 0);
}
