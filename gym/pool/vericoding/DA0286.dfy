// intent: Given n holds at increasing heights, remove exactly one hold (not the first or last) to minimize the track difficulty. The difficulty is the maximum difference between consecutive hold heights.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0286 (apps apps_test_1361; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(holds: seq<int>) {
    |holds| >= 3 && forall i :: 0 <= i < |holds| - 1 ==> holds[i] < holds[i + 1]
}

ghost function maxDiff(s: seq<int>): int
    requires |s| >= 2
    ensures maxDiff(s) >= 0
{
    if |s| <= 1 then 0
    else
        var maxSoFar := if s[1] - s[0] >= 0 then s[1] - s[0] else 0;
        maxDiffHelper(s, 2, maxSoFar)
}

ghost function maxDiffHelper(s: seq<int>, index: int, currentMax: int): int
    requires 1 <= index <= |s|
    requires currentMax >= 0
    ensures maxDiffHelper(s, index, currentMax) >= currentMax
    decreases |s| - index
{
    if index >= |s| then currentMax
    else
        var diff := s[index] - s[index - 1];
        var newMax := if diff > currentMax then diff else currentMax;
        maxDiffHelper(s, index + 1, newMax)
}
//== signature
method solve(holds: seq<int>) returns (result: int)
    requires ValidInput(holds)
    ensures result >= 0
    ensures exists k :: 1 <= k < |holds| - 1 && result == maxDiff(holds[..k] + holds[k+1..])
    ensures forall k :: 1 <= k < |holds| - 1 ==> result <= maxDiff(holds[..k] + holds[k+1..])
//== solution
method solve(holds: seq<int>) returns (result: int)
    requires ValidInput(holds)
    ensures result >= 0
    ensures exists k :: 1 <= k < |holds| - 1 && result == maxDiff(holds[..k] + holds[k+1..])
    ensures forall k :: 1 <= k < |holds| - 1 ==> result <= maxDiff(holds[..k] + holds[k+1..])

{
  var n := |holds|;
  var bestIndex := 1;
  var best := maxDiff(holds[..1] + holds[2..]);
  var i := 2;
  while i <= n - 2
    invariant 1 <= i <= n - 1
    invariant 1 <= bestIndex < n - 1
    invariant best == maxDiff(holds[..bestIndex] + holds[bestIndex+1..])
    invariant best >= 0
    invariant forall j :: 1 <= j < i ==> best <= maxDiff(holds[..j] + holds[j+1..])
    decreases n - i
  {
    var cur := maxDiff(holds[..i] + holds[i+1..]);
    if cur < best {
      best := cur;
      bestIndex := i;
    }
    i := i + 1;
  }
  result := best;
}
