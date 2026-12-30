//== preamble
ghost function sum(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum(s[1..])
}

ghost function day_walks(a: seq<int>, k: int, i: int): int
  requires 0 <= i && i < |a|
  decreases i
{
  // the port calls day_walks(a, k, i - 1) twice here; bound once with var, since check 4 compiles
  // this and the port's form takes exponential time there
  if i == 0 then a[0]
  else
    var prev := day_walks(a, k, i - 1);
    if prev + a[i] < k then k - prev else a[i]
}

ghost function fewest_walks(a: seq<int>, k: int, i: int): int
  requires 0 <= i && i <= |a|
  decreases i
{
  if i == 0 then 0 else fewest_walks(a, k, i - 1) + (day_walks(a, k, i - 1) - a[i - 1])
}
//== signature
method solve(a: vec<i64>, n: i64, k: i64) returns (additional_walks: i64, final_schedule: vec<i64>)
  requires forall i: int :: 0 <= i < |a| ==> a[i] >= 0
  requires |a| == n
  requires n >= 1
  requires k >= 0
  requires forall i: int {:trigger fewest_walks(a, k, i + 1)} :: 0 <= i < n ==> in_i64(fewest_walks(a, k, i + 1))
  ensures |final_schedule| == |a|
  ensures additional_walks >= 0
  ensures forall i: int :: 0 <= i < |a| ==> final_schedule[i] >= a[i]
  ensures forall i: int :: 0 <= i < |a| - 1 ==> final_schedule[i] + final_schedule[i + 1] >= k
  ensures additional_walks == sum(final_schedule) - sum(a)
  ensures additional_walks == fewest_walks(a, k, |a|)
//== solution
lemma sum_snoc(s: seq<int>, x: int)
  ensures sum(s + [x]) == sum(s) + x
  decreases |s|
{
  if |s| == 0 {
    assert s + [x] == [x];
  } else {
    assert (s + [x])[1..] == s[1..] + [x];
    sum_snoc(s[1..], x);
  }
}

method solve(a: vec<i64>, n: i64, k: i64) returns (additional_walks: i64, final_schedule: vec<i64>)
  requires forall i: int :: 0 <= i < |a| ==> a[i] >= 0
  requires |a| == n
  requires n >= 1
  requires k >= 0
  requires forall i: int {:trigger fewest_walks(a, k, i + 1)} :: 0 <= i < n ==> in_i64(fewest_walks(a, k, i + 1))
  ensures |final_schedule| == |a|
  ensures additional_walks >= 0
  ensures forall i: int :: 0 <= i < |a| ==> final_schedule[i] >= a[i]
  ensures forall i: int :: 0 <= i < |a| - 1 ==> final_schedule[i] + final_schedule[i + 1] >= k
  ensures additional_walks == sum(final_schedule) - sum(a)
  ensures additional_walks == fewest_walks(a, k, |a|)
{
  var fs: seq<i64> := [a[0]];
  var prev: int := a[0];
  var total: int := 0;
  assert a[..1] == [a[0]];
  assert sum([a[0] as int]) == a[0] + sum([]);
  var i := 1;
  while i < n
    invariant 1 <= i <= n
    invariant |fs| == i
    invariant prev == day_walks(a, k, i - 1)
    invariant prev >= a[i - 1]
    invariant prev == a[i - 1] || prev <= k
    invariant forall j: int :: 0 <= j < i ==> fs[j] == day_walks(a, k, j)
    invariant forall j: int :: 0 <= j < i ==> fs[j] >= a[j]
    invariant forall j: int :: 0 <= j < i - 1 ==> fs[j] + fs[j + 1] >= k
    invariant total == fewest_walks(a, k, i)
    invariant total >= 0
    invariant total == sum(fs) - sum(a[..i])
    decreases n - i
  {
    var cur := a[i];
    var fs0 := fs;
    assert fewest_walks(a, k, i + 1) == fewest_walks(a, k, i) + (day_walks(a, k, i) - a[i]);
    if prev < k - cur {
      total := total + (k - prev - cur);
      prev := k - prev;
    } else {
      prev := cur;
    }
    fs := fs + [prev];
    sum_snoc(fs0, prev);
    assert a[..i + 1] == a[..i] + [a[i]];
    sum_snoc(a[..i], a[i]);
    i := i + 1;
  }
  assert a[..n] == a;
  ghost var last := n - 1;
  assert 0 <= last < n;
  assert in_i64(fewest_walks(a, k, last + 1));
  additional_walks := total;
  final_schedule := fs;
}
