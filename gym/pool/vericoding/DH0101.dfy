// intent: This verification task implements a method to create a pile of stones with n levels. The first level contains n stones, and each subsequent level contains the next number with the same parity (odd/even) as n. This creates an arithmetic sequence where each level has 2 more stones than the previous level.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0101 (humaneval humaneval_100; MIT), solved by 4 of 9 models
//== preamble
ghost predicate ValidInput(n: int)
{
    n > 0
}

ghost predicate ValidPile(pile: seq<int>, n: int)
{
    && |pile| == n
    && (n > 0 ==> |pile| > 0 && pile[0] == n)
    && (forall i :: 0 <= i < |pile| ==> pile[i] == n + 2 * i)
    && (forall i :: 0 <= i < |pile| - 1 ==> pile[i+1] == pile[i] + 2)
}
//== signature
method make_a_pile(n: int) returns (pile: seq<int>)
    requires ValidInput(n)
    ensures ValidPile(pile, n)
//== solution
method make_a_pile(n: int) returns (pile: seq<int>)
    requires ValidInput(n)
    ensures ValidPile(pile, n)

{
  pile := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |pile| == i
    invariant forall j :: 0 <= j < i ==> pile[j] == n + 2 * j
    invariant i > 0 ==> pile[0] == n
    invariant forall j :: 0 <= j < i - 1 ==> pile[j+1] == pile[j] + 2
  {
    pile := pile + [n + 2 * i];
    i := i + 1;
  }
}
