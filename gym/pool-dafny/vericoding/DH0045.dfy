//== preamble
ghost predicate has_pair_sum_to_zero(l: seq<int>)
{
  exists i: int, j: int :: ((0 <= i && i < j) && j < |l|) && l[i] + l[j] == 0
}
//== signature
method pairs_sum_to_zero(l: vec<i64>) returns (result: bool)
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < |l|) ==> in_i64(l[i] + l[j])
  ensures result == has_pair_sum_to_zero(l)
//== solution
method pairs_sum_to_zero(l: vec<i64>) returns (result: bool)
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < |l|) ==> in_i64(l[i] + l[j])
  ensures result == has_pair_sum_to_zero(l)
{
  var n := |l|;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant forall x: int, y: int :: (0 <= x < i && x < y < n) ==> l[x] + l[y] != 0
  {
    var j := i + 1;
    while j < n
      invariant i < j <= n
      invariant forall y: int :: i < y < j ==> l[i] + l[y] != 0
    {
      if l[i] + l[j] == 0 {
        return true;
      }
      j := j + 1;
    }
    i := i + 1;
  }
  return false;
}
