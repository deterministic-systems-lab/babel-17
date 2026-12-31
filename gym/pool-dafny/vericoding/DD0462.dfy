//== preamble
//== signature
method best_time_to_buy_and_sell_stock(prices: vec<i64>) returns (max_profit: i64)
  requires 1 <= |prices| && |prices| <= 100000
  requires forall i: int :: 0 <= i && i < |prices| ==> 0 <= prices[i] && prices[i] <= 10000
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |prices|) ==> max_profit >= prices[j] - prices[i]
  ensures max_profit >= 0
  ensures max_profit == 0 || exists i: int, j: int :: ((0 <= i && i < j) && j < |prices|) && prices[j] - prices[i] == max_profit
//== solution
method best_time_to_buy_and_sell_stock(prices: vec<i64>) returns (max_profit: i64)
  requires 1 <= |prices| && |prices| <= 100000
  requires forall i: int :: 0 <= i && i < |prices| ==> 0 <= prices[i] && prices[i] <= 10000
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |prices|) ==> max_profit >= prices[j] - prices[i]
  ensures max_profit >= 0
  ensures max_profit == 0 || exists i: int, j: int :: ((0 <= i && i < j) && j < |prices|) && prices[j] - prices[i] == max_profit
{
  var best := 0;
  var lo := prices[0];
  ghost var li, bi, bj := 0, 0, 0;
  var k := 1;
  while k < |prices|
    invariant 1 <= k <= |prices|
    invariant 0 <= li < k && lo == prices[li]
    invariant forall q: int :: 0 <= q < k ==> lo <= prices[q]
    invariant forall x: int, y: int :: 0 <= x < y < k ==> best >= prices[y] - prices[x]
    invariant 0 <= best <= 10000
    invariant best == 0 || (0 <= bi < bj < k && prices[bj] - prices[bi] == best)
  {
    var x := prices[k];
    if x - lo > best {
      best, bi, bj := x - lo, li, k;
    }
    if x < lo {
      lo, li := x, k;
    }
    k := k + 1;
  }
  max_profit := best;
}
