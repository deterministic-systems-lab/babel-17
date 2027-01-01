//== preamble
ghost function abs_diff(a: int, b: int): int
{
  if a >= b then a - b else b - a
}
//== signature
method has_close_elements(numbers: vec<i64>, threshold: i64) returns (result: bool)
  requires forall i: int, j: int :: (0 <= i && i < |numbers|) && (0 <= j && j < |numbers|) ==> in_i64(abs_diff(numbers[i], numbers[j]))
  requires threshold >= 0
  ensures (!result) == (forall i: int, j: int :: ((0 <= i && i < |numbers|) && (0 <= j && j < |numbers|)) && i != j ==> abs_diff(numbers[i], numbers[j]) >= threshold)
//== solution
method has_close_elements(numbers: vec<i64>, threshold: i64) returns (result: bool)
  requires forall i: int, j: int :: (0 <= i && i < |numbers|) && (0 <= j && j < |numbers|) ==> in_i64(abs_diff(numbers[i], numbers[j]))
  requires threshold >= 0
  ensures (!result) == (forall i: int, j: int :: ((0 <= i && i < |numbers|) && (0 <= j && j < |numbers|)) && i != j ==> abs_diff(numbers[i], numbers[j]) >= threshold)
{
  var n := |numbers|;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant forall p: int, q: int :: ((0 <= p && p < i) && (0 <= q && q < n)) && p != q ==> abs_diff(numbers[p], numbers[q]) >= threshold
    decreases n - i
  {
    var j := 0;
    while j < n
      invariant 0 <= j <= n
      invariant forall q: int :: (0 <= q && q < j) && i != q ==> abs_diff(numbers[i], numbers[q]) >= threshold
      decreases n - j
    {
      var a := numbers[i];
      var b := numbers[j];
      var d := if a >= b then a - b else b - a;
      if i != j && d < threshold {
        assert abs_diff(numbers[i], numbers[j]) < threshold;
        return true;
      }
      j := j + 1;
    }
    i := i + 1;
  }
  return false;
}
