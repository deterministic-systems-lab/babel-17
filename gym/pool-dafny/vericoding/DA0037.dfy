//== preamble
ghost predicate valid_bucket(k: int, bucket_size: int)
{
  bucket_size >= 1 && tmod(k, bucket_size) == 0
}

ghost function hours_needed(k: int, bucket_size: int): int
  requires valid_bucket(k, bucket_size)
{
  tdiv(k, bucket_size)
}

ghost predicate is_optimal_choice(k: int, a: seq<int>, chosen_bucket: int)
{
  ((0 <= chosen_bucket && chosen_bucket < |a|) && valid_bucket(k, a[chosen_bucket]))
  && (forall i: int :: (0 <= i && i < |a|) && valid_bucket(k, a[i]) ==> a[i] <= a[chosen_bucket])
}
//== signature
method solve(k: i64, a: vec<i64>, n: i64) returns (result: i64)
  requires k >= 1
  requires forall i: int :: 0 <= i && i < |a| ==> a[i] >= 1
  requires |a| == n
  requires n >= 1
  requires exists i: int :: (0 <= i && i < |a|) && k % a[i] == 0
  ensures result >= 1
  ensures exists i: int :: (0 <= i && i < |a|) && is_optimal_choice(k, a, i) && result == hours_needed(k, a[i])
//== solution
lemma tmod_is_mod(k: int, b: int)
  requires k >= 0 && b >= 1
  ensures tmod(k, b) == k % b
  ensures tdiv(k, b) == k / b
{
  assert k == b * (k / b) + k % b;
}

lemma quotient_bounds(k: int, b: int)
  requires k >= 1 && b >= 1 && k % b == 0
  ensures 1 <= k / b <= k
{
  var q := k / b;
  assert k == b * q + k % b;
  assert k == b * q;
  assert q >= 0;
  if q == 0 {
    assert b * q == 0;
  }
  assert b * q == q + (b - 1) * q;
  assert (b - 1) * q >= 0;
}

method solve(k: i64, a: vec<i64>, n: i64) returns (result: i64)
  requires k >= 1
  requires forall i: int :: 0 <= i && i < |a| ==> a[i] >= 1
  requires |a| == n
  requires n >= 1
  requires exists i: int :: (0 <= i && i < |a|) && k % a[i] == 0
  ensures result >= 1
  ensures exists i: int :: (0 <= i && i < |a|) && is_optimal_choice(k, a, i) && result == hours_needed(k, a[i])
{
  var m := -1;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant -1 <= m < i
    invariant m >= 0 ==> valid_bucket(k, a[m]) && k % a[m] == 0
    invariant forall j: int :: (0 <= j && j < i) && valid_bucket(k, a[j]) ==> m >= 0 && a[j] <= a[m]
  {
    tmod_is_mod(k, a[i]);
    if k % a[i] == 0 {
      if m < 0 || a[i] > a[m] {
        m := i;
      }
    }
    i := i + 1;
  }
  ghost var w :| (0 <= w && w < |a|) && k % a[w] == 0;
  tmod_is_mod(k, a[w]);
  assert valid_bucket(k, a[w]);
  assert m >= 0;
  assert is_optimal_choice(k, a, m);
  tmod_is_mod(k, a[m]);
  quotient_bounds(k, a[m]);
  result := k / a[m];
  assert result == hours_needed(k, a[m]);
}
