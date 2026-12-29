// intent: Given an angle measurement in degrees, find the minimum number of vertices n for a regular n-gon that contains three vertices a, b, c such that the angle ∠abc equals the given angle. If no such n-gon exists, return -1.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0440 (apps apps_test_2465; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(angles: seq<int>)
{
  forall i :: 0 <= i < |angles| ==> 1 <= angles[i] < 180
}

ghost function ComputeAnswer(angle: int): int
  requires 1 <= angle < 180
{
  var g := gcd(angle, 180);
  var de_over_g := angle / g;
  var n180_over_g := 180 / g;
  if de_over_g == n180_over_g - 1 then n180_over_g * 2 else n180_over_g
}

ghost predicate CorrectOutput(angles: seq<int>, result: seq<int>)
  requires ValidInput(angles)
{
  |result| == |angles| &&
  forall i :: 0 <= i < |angles| ==> result[i] == ComputeAnswer(angles[i])
}
//== signature
method solve(angles: seq<int>) returns (result: seq<int>)
  requires ValidInput(angles)
  ensures CorrectOutput(angles, result)
//== solution
function gcd(a: int, b: int): int
  requires a >= 0 && b > 0
  ensures gcd(a, b) > 0
  decreases a
{
  if a == 0 then b else gcd(b % a, a)
}

method solve(angles: seq<int>) returns (result: seq<int>)
  requires ValidInput(angles)
  ensures CorrectOutput(angles, result)

{
  var n := |angles|;
  var a := new int[n];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant forall j :: 0 <= j < i ==> a[j] == ComputeAnswer(angles[j])
  {
    a[i] := ComputeAnswer(angles[i]);
    i := i + 1;
  }
  result := a[..];
}
