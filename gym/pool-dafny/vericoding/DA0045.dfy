//== preamble
lemma tmod_range(a: int, b: int)
  requires b > 0
  ensures -b < tmod(a, b) < b
{
  if a >= 0 {
    assert tmod(a, b) == a % b;
  } else {
    assert tmod(a, b) == -((-a) % b);
  }
}

ghost function normalize_angle(angle: int): int
  ensures 0 <= normalize_angle(angle) < 360
{
  tmod_range(angle, 360);
  if tmod(angle, 360) < 0 then tmod(angle, 360) + 360 else tmod(angle, 360)
}

ghost function deviation_from_vertical(angle: int): int
  requires 0 <= angle && angle < 360
{
  if angle <= 180 then angle else 360 - angle
}

ghost function image_angle_after_rotations(camera_angle: int, rotations: int): int
  requires 0 <= rotations && rotations <= 3
{
  normalize_angle(-camera_angle + 90 * rotations)
}

ghost function image_deviation_after_rotations(camera_angle: int, rotations: int): int
  requires 0 <= rotations && rotations <= 3
{
  deviation_from_vertical(image_angle_after_rotations(camera_angle, rotations))
}

ghost predicate is_optimal_rotations(camera_angle: int, result: int)
  requires 0 <= result && result <= 3
{
  forall k: int :: 0 <= k && k <= 3 ==>
    (image_deviation_after_rotations(camera_angle, result) < image_deviation_after_rotations(camera_angle, k)
     || (image_deviation_after_rotations(camera_angle, result) == image_deviation_after_rotations(camera_angle, k)
         && result <= k))
}
//== signature
method solve(x: i64) returns (result: i64)
  ensures 0 <= result
  ensures result <= 3
  ensures is_optimal_rotations(x, result)
//== solution
function deviation(x: int, k: int): int
  requires 0 <= k <= 3
  ensures deviation(x, k) == image_deviation_after_rotations(x, k)
{
  var t := tmod(-x + 90 * k, 360);
  var a := if t < 0 then t + 360 else t;
  assert a == normalize_angle(-x + 90 * k);
  if a <= 180 then a else 360 - a
}

method solve(x: i64) returns (result: i64)
  ensures 0 <= result
  ensures result <= 3
  ensures is_optimal_rotations(x, result)
{
  var best := 0;
  var best_dev := deviation(x, 0);
  var i := 1;
  while i <= 3
    invariant 1 <= i <= 4
    invariant 0 <= best < i
    invariant best_dev == image_deviation_after_rotations(x, best)
    invariant forall j: int :: 0 <= j < i ==>
      (best_dev < image_deviation_after_rotations(x, j)
       || (best_dev == image_deviation_after_rotations(x, j) && best <= j))
  {
    var d := deviation(x, i);
    if d < best_dev {
      best := i;
      best_dev := d;
    }
    i := i + 1;
  }
  assert is_optimal_rotations(x, best);
  result := best;
}
