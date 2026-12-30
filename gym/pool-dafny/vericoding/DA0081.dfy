//== preamble
ghost predicate valid_input(n: int, packets: seq<int>)
{
  (n >= 1 && |packets| == n) && (forall i: int :: 0 <= i < |packets| ==> packets[i] >= 1)
}

ghost predicate is_possible(n: int, packets: seq<int>)
  requires valid_input(n, packets)
{
  n >= 2 && (n > 2 || packets[0] != packets[1])
}

ghost predicate valid_solution(n: int, packets: seq<int>, result: seq<int>)
  requires valid_input(n, packets)
{
  if !is_possible(n, packets) then
    |result| == 0
  else
    ((|result| == 2 && result[0] == 1) && (1 <= result[1] && result[1] <= n))
    && (exists min_index: int ::
          ((0 <= min_index && min_index < |packets|) && result[1] == min_index + 1)
          && ((forall j: int :: 0 <= j < |packets| ==> packets[min_index] <= packets[j])
              && (forall k: int :: 0 <= k < min_index ==> packets[k] > packets[min_index])))
}
//== signature
method solve(packets: vec<i64>, n: i64) returns (result: vec<i64>)
  requires |packets| == n
  requires n >= 1
  requires forall i: int :: 0 <= i < |packets| ==> packets[i] >= 1
  ensures valid_solution(n, packets, result)
//== solution
method solve(packets: vec<i64>, n: i64) returns (result: vec<i64>)
  requires |packets| == n
  requires n >= 1
  requires forall i: int :: 0 <= i < |packets| ==> packets[i] >= 1
  ensures valid_solution(n, packets, result)
{
  if n == 1 || (n == 2 && packets[0] == packets[1]) {
    return [];
  }
  var m := 0;
  var i := 1;
  while i < n
    invariant 1 <= i <= n
    invariant 0 <= m < i
    invariant forall j: int :: 0 <= j < i ==> packets[m] <= packets[j]
    invariant forall k: int :: 0 <= k < m ==> packets[k] > packets[m]
    decreases n - i
  {
    if packets[i] < packets[m] {
      m := i;
    }
    i := i + 1;
  }
  result := [1, m + 1];
  assert ((0 <= m && m < |packets|) && result[1] == m + 1)
    && ((forall j: int :: 0 <= j < |packets| ==> packets[m] <= packets[j])
        && (forall k: int :: 0 <= k < m ==> packets[k] > packets[m]));
}
