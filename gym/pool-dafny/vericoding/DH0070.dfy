//== preamble
ghost predicate valid_input(arr: seq<int>)
{
  forall i: int :: (0 <= i && i < |arr|) ==> arr[i] >= 0
}

ghost predicate has_even_value(arr: seq<int>)
{
  exists i: int :: (0 <= i && i < |arr|) && tmod(arr[i], 2) == 0
}
//== signature
method pluck(arr: vec<i64>) returns (result: vec<i64>)
  requires valid_input(arr)
  ensures |arr| == 0 ==> |result| == 0
  ensures !has_even_value(arr) ==> |result| == 0
  ensures has_even_value(arr) ==> |result| == 2
  ensures |result| == 2 ==> (0 <= result[1] && result[1] < |arr|)
  ensures |result| == 2 ==> arr[result[1]] == result[0]
  ensures |result| == 2 ==> tmod(result[0], 2) == 0
  ensures |result| == 2 ==> (forall i: int :: ((0 <= i && i < |arr|) && arr[i] % 2 == 0) ==> result[0] <= arr[i])
  ensures |result| == 2 ==> (forall i: int :: (((0 <= i && i < |arr|) && arr[i] % 2 == 0) && arr[i] == result[0]) ==> result[1] <= i)
//== solution
method pluck(arr: vec<i64>) returns (result: vec<i64>)
  requires valid_input(arr)
  ensures |arr| == 0 ==> |result| == 0
  ensures !has_even_value(arr) ==> |result| == 0
  ensures has_even_value(arr) ==> |result| == 2
  ensures |result| == 2 ==> (0 <= result[1] && result[1] < |arr|)
  ensures |result| == 2 ==> arr[result[1]] == result[0]
  ensures |result| == 2 ==> tmod(result[0], 2) == 0
  ensures |result| == 2 ==> (forall i: int :: ((0 <= i && i < |arr|) && arr[i] % 2 == 0) ==> result[0] <= arr[i])
  ensures |result| == 2 ==> (forall i: int :: (((0 <= i && i < |arr|) && arr[i] % 2 == 0) && arr[i] == result[0]) ==> result[1] <= i)
{
  var best: int := -1;
  var bi: int := -1;
  var i := 0;
  while i < |arr|
    invariant 0 <= i <= |arr|
    invariant -1 <= bi < i
    invariant bi == -1 ==> forall j: int :: 0 <= j < i ==> arr[j] % 2 != 0
    invariant bi != -1 ==> arr[bi] == best && best % 2 == 0
    invariant bi != -1 ==> forall j: int :: 0 <= j < i && arr[j] % 2 == 0 ==> best <= arr[j]
    invariant bi != -1 ==> forall j: int :: 0 <= j < i && arr[j] == best ==> bi <= j
  {
    var x := arr[i];
    if x % 2 == 0 && (bi == -1 || x < best) {
      best := x;
      bi := i;
    }
    i := i + 1;
  }
  if bi == -1 {
    if has_even_value(arr) {
      var k :| 0 <= k < |arr| && tmod(arr[k], 2) == 0;
      assert arr[k] >= 0;
      assert false;
    }
    return [];
  }
  assert tmod(arr[bi], 2) == 0;
  result := [arr[bi], bi];
}
