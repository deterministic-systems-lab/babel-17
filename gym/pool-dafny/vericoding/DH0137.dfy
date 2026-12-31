//== preamble
ghost predicate valid_input(arr: seq<int>)
{
  forall i: int, j: int :: 0 <= i < j < |arr| ==> arr[i] != arr[j]
}

ghost predicate has_decrease_at(arr: seq<int>, i: int)
{
  1 <= i < |arr| && arr[i] < arr[i - 1]
}

ghost predicate is_largest_decrease_index(arr: seq<int>, result: int)
{
  has_decrease_at(arr, result)
  && (forall j: int :: result < j < |arr| ==> arr[j] >= arr[j - 1])
}

ghost predicate is_non_decreasing(arr: seq<int>)
{
  forall i: int :: 1 <= i < |arr| ==> arr[i] >= arr[i - 1]
}
//== signature
method can_arrange(arr: vec<i64>) returns (result: i64)
  requires valid_input(arr)
  ensures result == -1 || (0 < result && result < |arr|)
  ensures result == -1 ==> is_non_decreasing(arr)
  ensures result != -1 ==> is_largest_decrease_index(arr, result)
  ensures result != -1 ==> (exists i: int :: (1 <= i && i < |arr|) && has_decrease_at(arr, i))
//== solution
method can_arrange(arr: vec<i64>) returns (result: i64)
  requires valid_input(arr)
  ensures result == -1 || (0 < result && result < |arr|)
  ensures result == -1 ==> is_non_decreasing(arr)
  ensures result != -1 ==> is_largest_decrease_index(arr, result)
  ensures result != -1 ==> (exists i: int :: (1 <= i && i < |arr|) && has_decrease_at(arr, i))
{
  if |arr| <= 1 {
    return -1;
  }
  var i := |arr| - 1;
  while i >= 1
    invariant 0 <= i < |arr|
    invariant forall j: int :: i < j < |arr| ==> arr[j] >= arr[j - 1]
    decreases i
  {
    if arr[i] < arr[i - 1] {
      assert has_decrease_at(arr, i);
      return i;
    }
    i := i - 1;
  }
  return -1;
}
