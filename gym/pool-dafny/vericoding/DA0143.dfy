//== preamble
ghost function sum_contributions(hotels: seq<int>, d: int, i: int): int
  requires 0 <= i && i <= |hotels| - 1
  requires d > 0
  requires forall j: int :: 0 <= j && j < |hotels| - 1 ==> hotels[j] < hotels[j + 1]
  decreases i
{
  if i == 0 then 0
  else (if hotels[i] - hotels[i - 1] == 2 * d then 1
        else if hotels[i] - hotels[i - 1] > 2 * d then 2 else 0)
       + sum_contributions(hotels, d, i - 1)
}

ghost predicate correct_result(n: int, d: int, hotels: seq<int>, result: int)
  requires n > 0
  requires d > 0
  requires |hotels| == n
  requires forall i: int :: 0 <= i && i < n - 1 ==> hotels[i] < hotels[i + 1]
{
  result == 2 + sum_contributions(hotels, d, n - 1) && result >= 2
}
//== signature
method solve(hotels: vec<i64>, n: i64, d: i64) returns (result: i64)
  requires |hotels| == n
  requires n > 0
  requires d > 0
  requires forall i: int :: 0 <= i && i < n - 1 ==> hotels[i] < hotels[i + 1]
  requires forall i: int :: 1 <= i && i < n ==> in_i64(hotels[i] - hotels[i - 1])
  requires forall i: int :: 0 <= i && i < n ==> in_i64(2 + sum_contributions(hotels, d, i))
  ensures correct_result(n, d, hotels, result)
//== solution
method solve(hotels: vec<i64>, n: i64, d: i64) returns (result: i64)
  requires |hotels| == n
  requires n > 0
  requires d > 0
  requires forall i: int :: 0 <= i && i < n - 1 ==> hotels[i] < hotels[i + 1]
  requires forall i: int :: 1 <= i && i < n ==> in_i64(hotels[i] - hotels[i - 1])
  requires forall i: int :: 0 <= i && i < n ==> in_i64(2 + sum_contributions(hotels, d, i))
  ensures correct_result(n, d, hotels, result)
{
  var r: int := 2;
  var i: int := 1;
  while i < n
    invariant 1 <= i && i <= n
    invariant r == 2 + sum_contributions(hotels, d, i - 1)
    invariant r >= 2
    decreases n - i
  {
    var gap := hotels[i] - hotels[i - 1];
    assert gap > 0;
    if gap == 2 * d {
      r := r + 1;
    } else if gap > 2 * d {
      r := r + 2;
    }
    i := i + 1;
  }
  assert in_i64(2 + sum_contributions(hotels, d, n - 1));
  result := r;
}
