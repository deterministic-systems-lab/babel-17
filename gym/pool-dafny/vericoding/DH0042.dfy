//== preamble
ghost predicate has_triple_sum_to_zero(l: seq<int>)
{
  exists i: int, j: int, k: int :: ((0 <= i && i < j) && (j < k && k < |l|)) && (l[i] + l[j]) + l[k] == 0
}
//== signature
method triples_sum_to_zero(l: vec<i64>) returns (result: bool)
  requires forall i: int, j: int, k: int {:trigger l[i], l[j], l[k]} :: ((0 <= i && i < j) && (j < k && k < |l|)) ==> in_i64(l[i] + l[j])
  requires forall i: int, j: int, k: int :: ((0 <= i && i < j) && (j < k && k < |l|)) ==> in_i64((l[i] + l[j]) + l[k])
  ensures result == has_triple_sum_to_zero(l)
//== solution
method triples_sum_to_zero(l: vec<i64>) returns (result: bool)
  requires forall i: int, j: int, k: int {:trigger l[i], l[j], l[k]} :: ((0 <= i && i < j) && (j < k && k < |l|)) ==> in_i64(l[i] + l[j])
  requires forall i: int, j: int, k: int :: ((0 <= i && i < j) && (j < k && k < |l|)) ==> in_i64((l[i] + l[j]) + l[k])
  ensures result == has_triple_sum_to_zero(l)
{
  var n := |l|;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant forall a: int, b: int, c: int :: (0 <= a < i && a < b < c < n) ==> l[a] + l[b] + l[c] != 0
  {
    var j := i + 1;
    while j < n
      invariant i < j <= n
      invariant forall b: int, c: int :: (i < b < j && b < c < n) ==> l[i] + l[b] + l[c] != 0
    {
      var k := j + 1;
      while k < n
        invariant j < k <= n
        invariant forall c: int :: j < c < k ==> l[i] + l[j] + l[c] != 0
      {
        if l[i] + l[j] + l[k] == 0 {
          return true;
        }
        k := k + 1;
      }
      j := j + 1;
    }
    i := i + 1;
  }
  return false;
}
