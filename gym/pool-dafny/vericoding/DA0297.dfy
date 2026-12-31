//== preamble
ghost predicate valid_input(cities: seq<int>)
{
  |cities| >= 2
  && (forall i: int, j: int :: (0 <= i && i < j) && j < |cities| ==> cities[i] < cities[j])
}

ghost function min_distance(cities: seq<int>, i: int): int
  requires valid_input(cities)
  requires 0 <= i && i < |cities|
{
  if i == 0
  then cities[1] - cities[0]
  else if i == |cities| - 1
  then cities[i] - cities[i - 1]
  else if cities[i] - cities[i - 1] <= cities[i + 1] - cities[i]
  then cities[i] - cities[i - 1]
  else cities[i + 1] - cities[i]
}

ghost function max_distance(cities: seq<int>, i: int): int
  requires valid_input(cities)
  requires 0 <= i && i < |cities|
{
  if i == 0
  then cities[|cities| - 1] - cities[0]
  else if i == |cities| - 1
  then cities[i] - cities[0]
  else if cities[i] - cities[0] >= cities[|cities| - 1] - cities[i]
  then cities[i] - cities[0]
  else cities[|cities| - 1] - cities[i]
}
//== signature
method calculate_distances(cities: vec<i64>) returns (min_distances: vec<i64>, max_distances: vec<i64>)
  requires |cities| >= 2
  requires forall i: int, j: int :: (0 <= i && i < j) && j < |cities| ==> cities[i] < cities[j]
  requires in_i64(cities[|cities| - 1] - cities[0])
  ensures |min_distances| == |cities|
  ensures |max_distances| == |cities|
  ensures forall i: int :: 0 <= i && i < |cities| ==> min_distances[i] == min_distance(cities, i)
  ensures forall i: int :: 0 <= i && i < |cities| ==> max_distances[i] == max_distance(cities, i)
  ensures forall i: int :: 0 <= i && i < |cities| ==> min_distances[i] > 0
  ensures forall i: int :: 0 <= i && i < |cities| ==> max_distances[i] > 0
//== solution
method calculate_distances(cities: vec<i64>) returns (min_distances: vec<i64>, max_distances: vec<i64>)
  requires |cities| >= 2
  requires forall i: int, j: int :: (0 <= i && i < j) && j < |cities| ==> cities[i] < cities[j]
  requires in_i64(cities[|cities| - 1] - cities[0])
  ensures |min_distances| == |cities|
  ensures |max_distances| == |cities|
  ensures forall i: int :: 0 <= i && i < |cities| ==> min_distances[i] == min_distance(cities, i)
  ensures forall i: int :: 0 <= i && i < |cities| ==> max_distances[i] == max_distance(cities, i)
  ensures forall i: int :: 0 <= i && i < |cities| ==> min_distances[i] > 0
  ensures forall i: int :: 0 <= i && i < |cities| ==> max_distances[i] > 0
{
  var n := |cities|;
  var first := cities[0];
  var final := cities[n - 1];
  var mins: seq<i64> := [];
  var maxs: seq<i64> := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |mins| == i && |maxs| == i
    invariant forall j: int :: 0 <= j < i ==> mins[j] == min_distance(cities, j)
    invariant forall j: int :: 0 <= j < i ==> maxs[j] == max_distance(cities, j)
    invariant forall j: int :: 0 <= j < i ==> mins[j] > 0
    invariant forall j: int :: 0 <= j < i ==> maxs[j] > 0
  {
    var c := cities[i];
    assert first <= c <= final;
    var lo, hi;
    if i == 0 {
      lo, hi := cities[1] - c, final - c;
    } else if i == n - 1 {
      lo, hi := c - cities[i - 1], c - first;
    } else {
      assert cities[i - 1] < c < cities[i + 1] <= final;
      var left, right := c - cities[i - 1], cities[i + 1] - c;
      lo := if left <= right then left else right;
      hi := if c - first >= final - c then c - first else final - c;
    }
    assert lo == min_distance(cities, i) && hi == max_distance(cities, i);
    mins := mins + [lo];
    maxs := maxs + [hi];
    i := i + 1;
  }
  min_distances, max_distances := mins, maxs;
}
