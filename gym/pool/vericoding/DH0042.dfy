// intent: This verification task involves implementing a method to determine if there exist three distinct elements at different positions in a list of integers that sum to zero. The implementation should exhaustively check all possible combinations of three indices and return true if any triple sums to zero.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0042 (humaneval humaneval_040; MIT), solved by 7 of 9 models
//== preamble
ghost predicate HasTripleSumToZero(l: seq<int>)
{
    exists i, j, k :: 0 <= i < j < k < |l| && l[i] + l[j] + l[k] == 0
}
//== signature
method triples_sum_to_zero(l: seq<int>) returns (result: bool)
    ensures result == HasTripleSumToZero(l)
//== solution
method triples_sum_to_zero(l: seq<int>) returns (result: bool)
    ensures result == HasTripleSumToZero(l)

{
  /* code modified by LLM (iteration 2): Fixed loop invariants to properly track checked triples */
  if |l| < 3 {
    return false;
  }
  
  for i := 0 to |l| - 2
    invariant 0 <= i <= |l| - 2
    invariant forall a, b, c :: 0 <= a < b < c < |l| && a < i ==> l[a] + l[b] + l[c] != 0
  {
    for j := i + 1 to |l| - 1
      invariant i + 1 <= j <= |l| - 1
      invariant forall a, b, c :: 0 <= a < b < c < |l| && a < i ==> l[a] + l[b] + l[c] != 0
      invariant forall b, c :: i < b < c < |l| && b < j ==> l[i] + l[b] + l[c] != 0
    {
      for k := j + 1 to |l|
        invariant j + 1 <= k <= |l|
        invariant forall a, b, c :: 0 <= a < b < c < |l| && a < i ==> l[a] + l[b] + l[c] != 0
        invariant forall b, c :: i < b < c < |l| && b < j ==> l[i] + l[b] + l[c] != 0
        invariant forall c :: j < c < |l| && c < k ==> l[i] + l[j] + l[c] != 0
      {
        if l[i] + l[j] + l[k] == 0 {
          return true;
        }
      }
    }
  }
  return false;
}
