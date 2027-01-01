//== preamble
ghost predicate valid_output(numbers: seq<int>, delimiter: int, result: seq<int>)
{
  if |numbers| <= 1 then result == numbers
  else |result| == 2 * |numbers| - 1 && ((forall i: int :: 0 <= i && i < |numbers| ==> result[2 * i] == numbers[i]) && (forall i: int :: 0 <= i && i < |numbers| - 1 ==> result[2 * i + 1] == delimiter))
}
//== signature
method insert_delimiter(numbers: vec<i64>, delimiter: i64) returns (result: vec<i64>)
  requires in_i64(2 * |numbers| - 1)
  ensures valid_output(numbers, delimiter, result)
//== solution
method insert_delimiter(numbers: vec<i64>, delimiter: i64) returns (result: vec<i64>)
  requires in_i64(2 * |numbers| - 1)
  ensures valid_output(numbers, delimiter, result)
{
  var n := |numbers|;
  if n == 0 {
    return [];
  }
  var r: seq<i64> := [numbers[0]];
  var i := 1;
  while i < n
    invariant 1 <= i <= n
    invariant |r| == 2 * i - 1
    invariant forall j: int :: 0 <= j < i ==> r[2 * j] == numbers[j]
    invariant forall j: int :: 0 <= j < i - 1 ==> r[2 * j + 1] == delimiter
  {
    r := r + [delimiter, numbers[i]];
    i := i + 1;
  }
  assert n == 1 ==> r == numbers;
  result := r;
}
