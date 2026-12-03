// intent: function_signature: def order_by_points(nums: List[int]) -> List[int] Write a function which sorts the given list of integers in ascending order according to the sum of their digits. Note: if there are several items with similar sum of their digits, order them based on their index in original list.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0145 (humaneval humaneval_145_order_by_points; MIT), solved by 2 of 9 models
//== preamble
ghost function digits_sum_pos(n: int): int
  requires n >= 0
{
  if n < 10 then n else digits_sum_pos(n / 10) + n % 10
}
ghost function digits_sum(n: int): int {
  if n < 0 then digits_sum_pos(-n) else digits_sum_pos(n)
}
//== signature
method order_by_points(s: seq<int>) returns (sorted: seq<int>)

  ensures forall i, j :: 0 <= i < j < |sorted| ==> digits_sum(sorted[i]) <= digits_sum(sorted[j])
  ensures |sorted| == |s|
  ensures multiset(s) == multiset(sorted)
//== solution
method order_by_points(s: seq<int>) returns (sorted: seq<int>)

  ensures forall i, j :: 0 <= i < j < |sorted| ==> digits_sum(sorted[i]) <= digits_sum(sorted[j])
  ensures |sorted| == |s|
  ensures multiset(s) == multiset(sorted)

{
  sorted := s;
  var i := 0;
  while i < |sorted|
    invariant 0 <= i <= |sorted|
    invariant |sorted| == |s|
    invariant multiset(sorted) == multiset(s)
    invariant forall k, l :: 0 <= k < l < i ==> digits_sum(sorted[k]) <= digits_sum(sorted[l])
    invariant forall k :: 0 <= k < i ==> forall l :: i <= l < |sorted| ==> digits_sum(sorted[k]) <= digits_sum(sorted[l])
  {
    var minIdx := i;
    var j := i + 1;
    while j < |sorted|
      invariant i < j <= |sorted|
      invariant i <= minIdx < j
      invariant forall k :: i <= k < j ==> digits_sum(sorted[minIdx]) <= digits_sum(sorted[k])
    {
      if digits_sum(sorted[j]) < digits_sum(sorted[minIdx]) {
        minIdx := j;
      }
      j := j + 1;
    }
    if minIdx != i {
      var temp := sorted[i];
      sorted := sorted[i := sorted[minIdx]][minIdx := temp];
    }
    i := i + 1;
  }
}
