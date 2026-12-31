//== preamble
//== signature
method make_a_pile(n: i64) returns (pile: vec<i64>)
  requires n > 0
  requires n <= 1000
  ensures |pile| == n
  ensures n > 0 ==> |pile| > 0 && pile[0] == n
  ensures forall i: int :: (0 <= i && i < |pile|) ==> pile[i] == n + 2 * i
  ensures forall i: int :: (0 <= i && i < |pile| - 1) ==> pile[i + 1] == pile[i] + 2
//== solution
method make_a_pile(n: i64) returns (pile: vec<i64>)
  requires n > 0
  requires n <= 1000
  ensures |pile| == n
  ensures n > 0 ==> |pile| > 0 && pile[0] == n
  ensures forall i: int :: (0 <= i && i < |pile|) ==> pile[i] == n + 2 * i
  ensures forall i: int :: (0 <= i && i < |pile| - 1) ==> pile[i + 1] == pile[i] + 2
{
  pile := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |pile| == i
    invariant forall j: int :: 0 <= j < i ==> pile[j] == n + 2 * j
  {
    pile := pile + [n + 2 * i];
    i := i + 1;
  }
}
