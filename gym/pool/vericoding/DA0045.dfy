// intent: Given a camera rotation angle in degrees, determine the minimum number of 90-degree clockwise rotations needed to minimize the image's deviation from vertical orientation. When a camera rotates by x degrees, the image appears rotated by -x degrees.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0045 (apps apps_test_181; MIT), solved by 6 of 9 models
//== preamble
ghost function NormalizeAngle(angle: int): int
{
    var n := angle % 360;
    if n < 0 then n + 360 else n
}

ghost function DeviationFromVertical(angle: int): int
    requires 0 <= angle < 360
{
    if angle <= 180 then angle else 360 - angle
}

ghost function ImageAngleAfterRotations(cameraAngle: int, rotations: int): int
    requires 0 <= rotations <= 3
{
    NormalizeAngle(-cameraAngle + 90 * rotations)
}

ghost function ImageDeviationAfterRotations(cameraAngle: int, rotations: int): int
    requires 0 <= rotations <= 3
{
    DeviationFromVertical(ImageAngleAfterRotations(cameraAngle, rotations))
}

ghost predicate IsOptimalRotations(cameraAngle: int, result: int)
    requires 0 <= result <= 3
{
    forall k :: 0 <= k <= 3 ==> 
        var result_deviation := ImageDeviationAfterRotations(cameraAngle, result);
        var k_deviation := ImageDeviationAfterRotations(cameraAngle, k);
        result_deviation < k_deviation || (result_deviation == k_deviation && result <= k)
}
//== signature
method solve(x: int) returns (result: int)
    ensures 0 <= result <= 3
    ensures IsOptimalRotations(x, result)
//== solution
method solve(x: int) returns (result: int)
    ensures 0 <= result <= 3
    ensures IsOptimalRotations(x, result)

{
  var best := 0;
  var best_dev := ImageDeviationAfterRotations(x, best);
  var i := 1;
  while i <= 3
    invariant 1 <= i <= 4
    invariant 0 <= best <= 3
    invariant best_dev == ImageDeviationAfterRotations(x, best)
    invariant forall j :: 0 <= j < i ==> (best_dev < ImageDeviationAfterRotations(x, j) || (best_dev == ImageDeviationAfterRotations(x, j) && best <= j))
  {
    var d := ImageDeviationAfterRotations(x, i);
    if d < best_dev || (d == best_dev && i < best) {
      best := i;
      best_dev := d;
    }
    i := i + 1;
  }
  result := best;
}
