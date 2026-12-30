//== preamble
//== signature
method contains_consecutive_numbers(a: vec<i64>) returns (result: bool)
  ensures result == (exists i: int :: 0 <= i < |a| - 1 && a[i] + 1 == a[i + 1])
//== solution
method contains_consecutive_numbers(a: vec<i64>) returns (result: bool)
  ensures result == (exists i: int :: 0 <= i < |a| - 1 && a[i] + 1 == a[i + 1])
{
  var i := 0;
  while i < |a| - 1
    invariant 0 <= i <= |a|
    invariant forall j: int :: 0 <= j < i && j < |a| - 1 ==> a[j] + 1 != a[j + 1]
  {
    if a[i] + 1 == a[i + 1] {
      return true;
    }
    i := i + 1;
  }
  return false;
}
