//== preamble
ghost function max_up_to(numbers: seq<int>, index: int): int
  requires 0 <= index && index < |numbers|
  decreases index
{
  // the port calls max_up_to(numbers, index - 1) twice here; bound once with var, since check 4
  // compiles this and the port's form takes exponential time there
  if index == 0 then numbers[0]
  else
    var prev := max_up_to(numbers, index - 1);
    if numbers[index] > prev then numbers[index] else prev
}
//== signature
method rolling_max(numbers: vec<i64>) returns (result: vec<i64>)
  ensures |result| == |numbers|
  ensures |numbers| == 0 ==> |result| == 0
  ensures |numbers| > 0 ==> |result| > 0
  ensures forall i: int :: 0 <= i && i < |result| ==> result[i] == max_up_to(numbers, i)
  ensures forall i: int :: 0 <= i && i < |result| ==> (forall j: int :: 0 <= j && j <= i ==> numbers[j] <= result[i])
  ensures forall i: int :: 0 <= i && i < |result| ==> (exists j: int :: (0 <= j && j <= i) && numbers[j] == result[i])
//== solution
method rolling_max(numbers: vec<i64>) returns (result: vec<i64>)
  ensures |result| == |numbers|
  ensures |numbers| == 0 ==> |result| == 0
  ensures |numbers| > 0 ==> |result| > 0
  ensures forall i: int :: 0 <= i && i < |result| ==> result[i] == max_up_to(numbers, i)
  ensures forall i: int :: 0 <= i && i < |result| ==> (forall j: int :: 0 <= j && j <= i ==> numbers[j] <= result[i])
  ensures forall i: int :: 0 <= i && i < |result| ==> (exists j: int :: (0 <= j && j <= i) && numbers[j] == result[i])
{
  var r: seq<i64> := [];
  var cur: i64 := 0;
  ghost var at := 0;
  ghost var w: seq<int> := [];
  var i := 0;
  while i < |numbers|
    invariant 0 <= i <= |numbers|
    invariant |r| == i
    invariant i > 0 ==> cur == max_up_to(numbers, i - 1)
    invariant i > 0 ==> 0 <= at < i && numbers[at] == cur
    invariant forall j: int :: 0 <= j < i ==> numbers[j] <= cur
    invariant forall k: int :: 0 <= k < i ==> r[k] == max_up_to(numbers, k)
    invariant forall k: int :: 0 <= k < i ==> (forall j: int :: 0 <= j <= k ==> numbers[j] <= r[k])
    invariant |w| == i
    invariant forall k: int :: 0 <= k < i ==> 0 <= w[k] <= k && numbers[w[k]] == r[k]
  {
    if i == 0 || numbers[i] > cur {
      cur := numbers[i];
      at := i;
    }
    assert cur == max_up_to(numbers, i);
    assert numbers[at] == cur;
    r := r + [cur];
    w := w + [at];
    i := i + 1;
  }
  assert forall k: int :: 0 <= k < i ==> (exists j: int :: (0 <= j && j <= k) && numbers[j] == r[k]) by {
    forall k: int | 0 <= k < i
      ensures exists j: int :: (0 <= j && j <= k) && numbers[j] == r[k]
    {
      assert numbers[w[k]] == r[k];
    }
  }
  result := r;
}
