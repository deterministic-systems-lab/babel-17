//== preamble
ghost function sum_contributions(a: seq<int>, b: seq<int>): int
  requires |a| == |b|
  decreases |a|
{
  if |a| == 0
  then 0
  else (if b[0] > 1 && 2 * a[0] >= b[0] then (b[0] / 2) * (b[0] - b[0] / 2) else -1) + sum_contributions(a[1..], b[1..])
}
//== signature
method solve(a: vec<i64>, b: vec<i64>) returns (result: i64)
  requires |a| == |b|
  requires forall i: int :: ((0 <= i && i < |a|) && (b[i] > 1 && 2 * a[i] >= b[i])) ==> in_i64((b[i] / 2) * (b[i] - b[i] / 2))
  requires forall i: int :: (0 <= i && i < |a|) ==> in_i64(sum_contributions(a[i..], b[i..]))
  ensures result == sum_contributions(a, b)
//== solution
lemma unfold_at(a: seq<int>, b: seq<int>, i: int)
  requires |a| == |b|
  requires 0 <= i < |a|
  ensures sum_contributions(a[i..], b[i..]) == (if b[i] > 1 && 2 * a[i] >= b[i] then (b[i] / 2) * (b[i] - b[i] / 2) else -1) + sum_contributions(a[i + 1..], b[i + 1..])
{
  assert a[i..][0] == a[i];
  assert b[i..][0] == b[i];
  assert a[i..][1..] == a[i + 1..];
  assert b[i..][1..] == b[i + 1..];
}

method solve(a: vec<i64>, b: vec<i64>) returns (result: i64)
  requires |a| == |b|
  requires forall i: int :: ((0 <= i && i < |a|) && (b[i] > 1 && 2 * a[i] >= b[i])) ==> in_i64((b[i] / 2) * (b[i] - b[i] / 2))
  requires forall i: int :: (0 <= i && i < |a|) ==> in_i64(sum_contributions(a[i..], b[i..]))
  ensures result == sum_contributions(a, b)
{
  var total: int := 0;
  var i := |a|;
  while i > 0
    invariant 0 <= i <= |a|
    invariant total == sum_contributions(a[i..], b[i..])
  {
    i := i - 1;
    var bi := b[i];
    var c := -1;
    if bi > 1 && 2 * a[i] >= bi {
      c := (bi / 2) * (bi - bi / 2);
    }
    unfold_at(a, b, i);
    total := c + total;
  }
  assert a[0..] == a && b[0..] == b;
  if |a| > 0 {
    assert in_i64(sum_contributions(a[0..], b[0..]));
  }
  result := total;
}
