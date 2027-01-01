//== preamble
//== signature
method max_profit(prices: vec<i64>) returns (result: i64)
  requires forall i: int :: 0 <= i < |prices| ==> prices[i] >= 0
  ensures result >= 0
  ensures ((result == 0 && |prices| == 0) || (exists i: int, j: int :: (((0 <= i && i < j) && j < |prices|) && prices[j] >= prices[i]) && prices[j] - prices[i] == result)) || (forall i: int, j: int :: ((0 <= i && i < j) && j < |prices|) ==> prices[j] < prices[i])
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |prices|) ==> result >= prices[j] - prices[i]
  ensures result == 0 || (exists i: int, j: int :: ((0 <= i && i < j) && j < |prices|) && prices[j] - prices[i] == result)
//== solution
method max_profit(prices: vec<i64>) returns (result: i64)
  requires forall i: int :: 0 <= i < |prices| ==> prices[i] >= 0
  ensures result >= 0
  ensures ((result == 0 && |prices| == 0) || (exists i: int, j: int :: (((0 <= i && i < j) && j < |prices|) && prices[j] >= prices[i]) && prices[j] - prices[i] == result)) || (forall i: int, j: int :: ((0 <= i && i < j) && j < |prices|) ==> prices[j] < prices[i])
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |prices|) ==> result >= prices[j] - prices[i]
  ensures result == 0 || (exists i: int, j: int :: ((0 <= i && i < j) && j < |prices|) && prices[j] - prices[i] == result)
{
  if |prices| == 0 {
    return 0;
  }
  var best: int := 0;
  var found := false;
  ghost var bi: int := 0;
  ghost var bj: int := 0;
  var lo: int := prices[0];
  ghost var li: int := 0;
  var k := 1;
  while k < |prices|
    invariant 1 <= k <= |prices|
    invariant 0 <= li < k && lo == prices[li]
    invariant forall q :: 0 <= q < k ==> lo <= prices[q]
    invariant best >= 0
    invariant !found ==> best == 0
    invariant forall a, b :: 0 <= a < b < k ==> best >= prices[b] - prices[a]
    invariant found ==> 0 <= bi < bj < k && prices[bj] >= prices[bi] && prices[bj] - prices[bi] == best
    invariant !found ==> forall a, b :: 0 <= a < b < k ==> prices[b] < prices[a]
  {
    var x := prices[k];
    if x >= lo {
      if !found || x - lo > best {
        best := x - lo;
        bi := li;
        bj := k;
        found := true;
      }
    } else {
      lo := x;
      li := k;
    }
    k := k + 1;
  }
  if found {
    assert ((0 <= bi && bi < bj) && bj < |prices|) && prices[bj] >= prices[bi] && prices[bj] - prices[bi] == best;
  }
  result := best;
}
