//== preamble
ghost function count_less_than_spec(numbers: seq<int>, threshold: int): int
  decreases |numbers|
{
  if |numbers| == 0 then 0
  else if numbers[0] < threshold then 1 + count_less_than_spec(numbers[1..], threshold)
  else count_less_than_spec(numbers[1..], threshold)
}
//== signature
method count_less_than(numbers: vec<i64>, threshold: i64) returns (result: i64)
  ensures result >= 0
  ensures result == count_less_than_spec(numbers, threshold)
//== solution
method count_less_than(numbers: vec<i64>, threshold: i64) returns (result: i64)
  ensures result >= 0
  ensures result == count_less_than_spec(numbers, threshold)
{
  var c := 0;
  var i := |numbers|;
  while i > 0
    invariant 0 <= i <= |numbers|
    invariant 0 <= c <= |numbers| - i
    invariant c == count_less_than_spec(numbers[i..], threshold)
    decreases i
  {
    var j := i - 1;
    assert numbers[j..][1..] == numbers[i..];
    if numbers[j] < threshold {
      c := c + 1;
    }
    i := j;
  }
  assert numbers[0..] == numbers;
  return c;
}
