//== preamble
ghost function count_mismatched_pairs(arr: seq<int>): int
{
  count_mismatched_pairs_up_to(arr, |arr| / 2)
}

ghost function count_mismatched_pairs_up_to(arr: seq<int>, limit: int): int
  requires 0 <= limit
  requires limit <= |arr| / 2
  decreases limit
{
  if limit == 0
  then 0
  else (if arr[limit - 1] != arr[|arr| - limit] then 1 else 0) + count_mismatched_pairs_up_to(arr, limit - 1)
}

ghost predicate can_make_palindromic_with_changes(arr: seq<int>, num_changes: int)
{
  num_changes >= 0 && num_changes >= count_mismatched_pairs(arr)
}
//== signature
method smallest_change(arr: vec<i64>) returns (changes: i64)
  ensures changes >= 0
  ensures changes <= |arr| / 2
  ensures changes == count_mismatched_pairs(arr)
  ensures |arr| <= 1 ==> changes == 0
  ensures forall c: int :: (0 <= c && c < changes) ==> !can_make_palindromic_with_changes(arr, c)
  ensures can_make_palindromic_with_changes(arr, changes)
//== solution
method smallest_change(arr: vec<i64>) returns (changes: i64)
  ensures changes >= 0
  ensures changes <= |arr| / 2
  ensures changes == count_mismatched_pairs(arr)
  ensures |arr| <= 1 ==> changes == 0
  ensures forall c: int :: (0 <= c && c < changes) ==> !can_make_palindromic_with_changes(arr, c)
  ensures can_make_palindromic_with_changes(arr, changes)
{
  var half := |arr| / 2;
  var cnt := 0;
  var i := 0;
  while i < half
    invariant 0 <= i <= half
    invariant 0 <= cnt <= i
    invariant cnt == count_mismatched_pairs_up_to(arr, i)
  {
    if arr[i] != arr[|arr| - 1 - i] {
      cnt := cnt + 1;
    }
    i := i + 1;
  }
  changes := cnt;
}
