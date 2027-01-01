//== preamble
ghost predicate valid_input(n: int, k: int, a: seq<int>)
{
  ((k > 0 && |a| == k) && (forall i: int :: 0 <= i && i < k ==> a[i] > 0)) && n >= 0
}

ghost function hamsters_transported(n: int, capacity: int): int
  requires capacity > 0
{
  capacity * tdiv(n, capacity)
}

ghost predicate optimal_solution(n: int, a: seq<int>, box_type: int, num_boxes: int)
  requires valid_input(n, |a|, a)
  requires 1 <= box_type && box_type <= |a|
{
  num_boxes == n / a[box_type - 1]
  && (forall i: int :: 0 <= i && i < |a| ==> hamsters_transported(n, a[box_type - 1]) >= hamsters_transported(n, a[i]))
}
//== signature
method solve(n: i64, a: vec<i64>, k: i64) returns (box_type: i64, num_boxes: i64)
  requires n >= 0
  requires |a| == k
  requires k > 0
  requires forall i: int :: 0 <= i && i < k ==> a[i] > 0
  ensures 1 <= box_type
  ensures box_type <= k
  ensures num_boxes >= 0
  ensures optimal_solution(n, a, box_type, num_boxes)
//== solution
lemma div_bounds(n: int, c: int)
  requires n >= 0 && c >= 1
  ensures 0 <= n / c <= n
{
  assert n == c * (n / c) + n % c;
  if n / c > n {
    assert c * (n / c) >= n / c;
  }
}

method solve(n: i64, a: vec<i64>, k: i64) returns (box_type: i64, num_boxes: i64)
  requires n >= 0
  requires |a| == k
  requires k > 0
  requires forall i: int :: 0 <= i && i < k ==> a[i] > 0
  ensures 1 <= box_type
  ensures box_type <= k
  ensures num_boxes >= 0
  ensures optimal_solution(n, a, box_type, num_boxes)
{
  var best: int := 0;
  var best_t: int := a[0] * (n / a[0]);
  assert best_t == hamsters_transported(n, a[0]);
  var i: int := 1;
  while i < k
    invariant 1 <= i <= k
    invariant 0 <= best < i
    invariant best_t == hamsters_transported(n, a[best])
    invariant forall j: int :: 0 <= j < i ==> hamsters_transported(n, a[best]) >= hamsters_transported(n, a[j])
    decreases k - i
  {
    var t: int := a[i] * (n / a[i]);
    assert t == hamsters_transported(n, a[i]);
    if t > best_t {
      best := i;
      best_t := t;
    }
    i := i + 1;
  }
  div_bounds(n, a[best]);
  box_type := best + 1;
  num_boxes := n / a[best];
}
