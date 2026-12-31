//== preamble
ghost function count_denied_people(groups: seq<int>, a: int, b: int): int
  requires a >= 0 && b >= 0
  requires forall i: int :: 0 <= i < |groups| ==> groups[i] == 1 || groups[i] == 2
{
  count_denied_people_with_half(groups, a, b, 0)
}

ghost function count_denied_people_with_half(groups: seq<int>, a: int, b: int, half_occupied: int): int
  requires (a >= 0 && b >= 0) && half_occupied >= 0
  requires forall i: int :: 0 <= i < |groups| ==> groups[i] == 1 || groups[i] == 2
  decreases |groups|
{
  if |groups| == 0
  then 0
  else if groups[0] == 2
  then
    if b > 0
    then count_denied_people_with_half(groups[1..], a, b - 1, half_occupied)
    else 2 + count_denied_people_with_half(groups[1..], a, b, half_occupied)
  else if a > 0
  then count_denied_people_with_half(groups[1..], a - 1, b, half_occupied)
  else if b > 0
  then count_denied_people_with_half(groups[1..], a, b - 1, half_occupied + 1)
  else if half_occupied > 0
  then count_denied_people_with_half(groups[1..], a, b, half_occupied - 1)
  else 1 + count_denied_people_with_half(groups[1..], a, b, half_occupied)
}
//== signature
method solve(groups: vec<i64>, n: i64, a: i64, b: i64) returns (denied: i64)
  requires |groups| == n
  requires n >= 1
  requires a >= 1
  requires b >= 1
  requires forall i: int :: 0 <= i < |groups| ==> groups[i] == 1 || groups[i] == 2
  requires in_i64(count_denied_people(groups, a, b))
  ensures denied >= 0
  ensures denied == count_denied_people(groups, a, b)
//== solution
method solve(groups: vec<i64>, n: i64, a: i64, b: i64) returns (denied: i64)
  requires |groups| == n
  requires n >= 1
  requires a >= 1
  requires b >= 1
  requires forall i: int :: 0 <= i < |groups| ==> groups[i] == 1 || groups[i] == 2
  requires in_i64(count_denied_people(groups, a, b))
  ensures denied >= 0
  ensures denied == count_denied_people(groups, a, b)
{
  var avail_a := a as int;
  var avail_b := b as int;
  var half := 0;
  var d := 0;
  var i := 0;
  assert groups[0..] == groups;
  while i < |groups|
    invariant 0 <= i <= |groups|
    invariant avail_a >= 0 && avail_b >= 0 && half >= 0
    invariant d >= 0
    invariant d + count_denied_people_with_half(groups[i..], avail_a, avail_b, half) == count_denied_people(groups, a, b)
    decreases |groups| - i
  {
    assert groups[i..][1..] == groups[i + 1..];
    var g := groups[i];
    if g == 2 {
      if avail_b > 0 {
        avail_b := avail_b - 1;
      } else {
        d := d + 2;
      }
    } else {
      if avail_a > 0 {
        avail_a := avail_a - 1;
      } else if avail_b > 0 {
        avail_b := avail_b - 1;
        half := half + 1;
      } else if half > 0 {
        half := half - 1;
      } else {
        d := d + 1;
      }
    }
    i := i + 1;
  }
  assert groups[i..] == [];
  denied := d;
}
