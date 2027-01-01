//== preamble
ghost function gcd(a: int, b: int): int
  requires a >= 0 && b >= 0
  ensures a > 0 ==> gcd(a, b) > 0
  decreases b
{
  if b == 0 then a else gcd(b, a % b)
}

ghost predicate valid_input(angles: seq<int>)
{
  forall i: int :: (0 <= i && i < |angles|) ==> (1 <= angles[i] && angles[i] < 180)
}

ghost function compute_answer(angle: int): int
  requires 1 <= angle && angle < 180
{
  if angle / gcd(angle, 180) == 180 / gcd(angle, 180) - 1
  then (180 / gcd(angle, 180)) * 2
  else 180 / gcd(angle, 180)
}

ghost predicate correct_output(angles: seq<int>, result: seq<int>)
  requires valid_input(angles)
{
  |result| == |angles|
  && (forall i: int :: (0 <= i && i < |angles|) ==> result[i] == compute_answer(angles[i]))
}
//== signature
method solve(angles: vec<i64>) returns (result: vec<i64>)
  requires valid_input(angles)
  ensures correct_output(angles, result)
//== solution
lemma div_le(x: int, u: int)
  requires x >= 0 && u >= 1
  ensures 0 <= x / u <= x
{
  var q := x / u;
  assert x == u * q + x % u;
  assert q >= 0;
  assert u * q == q + (u - 1) * q;
  assert (u - 1) * q >= 0;
}

method answer(angle: i64) returns (r: i64)
  requires 1 <= angle && angle < 180
  ensures r == compute_answer(angle)
{
  var u: int := angle;
  var v: int := 180;
  while v != 0
    invariant u > 0 && v >= 0
    invariant gcd(u, v) == gcd(angle, 180)
    decreases v
  {
    var t := u % v;
    u := v;
    v := t;
  }
  div_le(180, u);
  var n180 := 180 / u;
  if angle / u == n180 - 1 {
    r := n180 * 2;
  } else {
    r := n180;
  }
}

method solve(angles: vec<i64>) returns (result: vec<i64>)
  requires valid_input(angles)
  ensures correct_output(angles, result)
{
  var res: seq<i64> := [];
  var i := 0;
  while i < |angles|
    invariant 0 <= i <= |angles|
    invariant |res| == i
    invariant forall j: int :: 0 <= j < i ==> res[j] == compute_answer(angles[j])
  {
    var r := answer(angles[i]);
    res := res + [r];
    i := i + 1;
  }
  result := res;
}
