// intent: Given a list of integers, determine if there exist two distinct elements at different positions that sum to zero. This task requires implementing an efficient algorithm to check for the existence of such a pair.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0045 (humaneval humaneval_043; MIT), solved by 5 of 9 models
//== preamble
ghost predicate HasPairSumToZero(l: seq<int>)
{
    exists i, j :: 0 <= i < j < |l| && l[i] + l[j] == 0
}
//== signature
method pairs_sum_to_zero(l: seq<int>) returns (result: bool)
    ensures result == HasPairSumToZero(l)
//== solution
method pairs_sum_to_zero(l: seq<int>) returns (result: bool)
    ensures result == HasPairSumToZero(l)

{
  result := false;
  var i := 0;
  while i < |l|
    invariant 0 <= i <= |l|
    invariant !result ==> forall x, y :: 0 <= x < i && x < y < |l| ==> l[x] + l[y] != 0
    invariant result ==> HasPairSumToZero(l)
  {
    var j := i + 1;
    while j < |l|
      invariant i < j <= |l|
      invariant !result ==> forall y :: i < y < j ==> l[i] + l[y] != 0
      invariant !result ==> forall x, y :: 0 <= x < i && x < y < |l| ==> l[x] + l[y] != 0
      invariant result ==> HasPairSumToZero(l)
    {
      if l[i] + l[j] == 0 {
        result := true;
        return;
      }
      j := j + 1;
    }
    i := i + 1;
  }
}
