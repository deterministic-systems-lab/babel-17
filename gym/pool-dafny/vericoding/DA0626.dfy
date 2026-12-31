//== preamble
ghost function sum(scores: seq<int>): int
  decreases |scores|
{
  if |scores| == 0 then 0 else scores[0] + sum(scores[1..])
}

ghost predicate all_multiples_of_10(scores: seq<int>)
{
  forall i: int :: (0 <= i && i < |scores|) ==> tmod(scores[i], 10) == 0
}

ghost predicate is_smallest_non_multiple(scores: seq<int>, value: int)
{
  ((value in scores) && (tmod(value, 10) != 0))
  && (forall x: int :: ((x in scores) && (tmod(x, 10) != 0)) ==> (value <= x))
}

ghost predicate correct_result(scores: seq<int>, result: int)
{
  if tmod(sum(scores), 10) != 0 then
    result == sum(scores)
  else if all_multiples_of_10(scores) then
    result == 0
  else
    // the bound "smallest_non_multiple in scores", which is_smallest_non_multiple implies, is
    // stated here so that the exists compiles
    exists smallest_non_multiple: int :: (smallest_non_multiple in scores)
      && is_smallest_non_multiple(scores, smallest_non_multiple)
      && (result == sum(scores) - smallest_non_multiple)
}
//== signature
method solve(scores: vec<i64>) returns (result: i64)
  requires |scores| > 0
  requires |scores| <= 100
  requires forall i: int :: (0 <= i && i < |scores|) ==> ((1 <= scores[i]) && (scores[i] <= 100))
  ensures correct_result(scores, result)
//== solution
lemma sum_snoc(s: seq<int>, x: int)
  ensures sum(s + [x]) == sum(s) + x
  decreases |s|
{
  if |s| == 0 {
    assert s + [x] == [x];
    assert [x][1..] == [];
  } else {
    assert (s + [x])[1..] == s[1..] + [x];
    sum_snoc(s[1..], x);
  }
}

method solve(scores: vec<i64>) returns (result: i64)
  requires |scores| > 0
  requires |scores| <= 100
  requires forall i: int :: (0 <= i && i < |scores|) ==> ((1 <= scores[i]) && (scores[i] <= 100))
  ensures correct_result(scores, result)
{
  var n := |scores|;
  var total := 0;
  var best := -1;
  var i := 0;
  assert scores[..0] == [];
  while i < n
    invariant 0 <= i <= n
    invariant total == sum(scores[..i])
    invariant 0 <= total <= 100 * i
    invariant -1 <= best < i
    invariant best == -1 ==> forall j: int :: 0 <= j < i ==> scores[j] % 10 == 0
    invariant best >= 0 ==> scores[best] % 10 != 0
    invariant best >= 0 ==> forall j: int :: 0 <= j < i && scores[j] % 10 != 0 ==> scores[best] <= scores[j]
  {
    var x := scores[i];
    if x % 10 != 0 && (best == -1 || x < scores[best]) {
      best := i;
    }
    assert scores[..i + 1] == scores[..i] + [x];
    sum_snoc(scores[..i], x);
    total := total + x;
    i := i + 1;
  }
  assert scores[..n] == scores;
  assert tmod(total, 10) == total % 10;
  if total % 10 != 0 {
    return total;
  }
  if best == -1 {
    assert forall j: int :: 0 <= j < n ==> tmod(scores[j], 10) == scores[j] % 10;
    assert all_multiples_of_10(scores);
    return 0;
  }
  assert tmod(scores[best], 10) == scores[best] % 10;
  assert !all_multiples_of_10(scores);
  forall x: int | x in scores && tmod(x, 10) != 0
    ensures scores[best] <= x
  {
    var j :| 0 <= j < n && scores[j] == x;
    assert tmod(x, 10) == x % 10;
  }
  assert is_smallest_non_multiple(scores, scores[best]);
  return total - scores[best];
}
