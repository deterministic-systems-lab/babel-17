//== preamble
ghost predicate is_valid_jump_path(path: seq<int>, nums: seq<int>)
{
  (forall i: int :: 0 <= i < |path| ==> 0 <= path[i] < |nums|)
  && ((forall i: int :: 0 <= i < |path| - 1 ==> path[i + 1] > path[i])
  && (|path| >= 1
  && (path[0] == 0
  && (path[|path| - 1] == |nums| - 1
  && (forall i: int :: 0 <= i < |path| - 1 ==> path[i + 1] <= path[i] + nums[path[i]])))))
}
//== signature
method can_jump(nums: vec<i64>) returns (reachable: bool)
  requires |nums| > 0
  requires |nums| <= 10000
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] >= 0
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] <= 10000
  ensures reachable == (exists path: seq<int> :: is_valid_jump_path(path, nums))
//== solution
ghost predicate path_to(path: seq<int>, nums: seq<int>, k: int)
{
  (forall i: int :: 0 <= i < |path| ==> 0 <= path[i] < |nums|)
  && (forall i: int :: 0 <= i < |path| - 1 ==> path[i + 1] > path[i])
  && |path| >= 1
  && path[0] == 0
  && path[|path| - 1] == k
  && (forall i: int :: 0 <= i < |path| - 1 ==> path[i + 1] <= path[i] + nums[path[i]])
}

ghost predicate witnessed(wit: seq<seq<int>>, nums: seq<int>, reach: int)
{
  forall k: int :: 0 <= k <= reach && k < |nums| && k < |wit| ==> path_to(wit[k], nums, k)
}

ghost predicate capped(nums: seq<int>, i: int, reach: int)
{
  forall k: int :: 0 <= k < i && k < |nums| ==> k + nums[k] <= reach
}

lemma extend(p: seq<int>, nums: seq<int>, i: int, k: int)
  requires 0 <= i < |nums|
  requires path_to(p, nums, i)
  requires i < k <= i + nums[i]
  requires k < |nums|
  ensures path_to(p + [k], nums, k)
{
  var q := p + [k];
  assert q[|q| - 2] == i;
  forall j | 0 <= j < |q| - 1
    ensures q[j + 1] > q[j] && q[j + 1] <= q[j] + nums[q[j]]
  {
    if j < |p| - 1 {
      assert q[j] == p[j] && q[j + 1] == p[j + 1];
    }
  }
}

lemma stuck(nums: seq<int>, i: int, reach: int, p: seq<int>, m: int)
  requires capped(nums, i, reach)
  requires i > reach
  requires reach >= 0
  requires is_valid_jump_path(p, nums)
  requires 0 <= m < |p|
  ensures p[m] <= reach
  decreases m
{
  if m > 0 {
    stuck(nums, i, reach, p, m - 1);
  }
}

method can_jump(nums: vec<i64>) returns (reachable: bool)
  requires |nums| > 0
  requires |nums| <= 10000
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] >= 0
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] <= 10000
  ensures reachable == (exists path: seq<int> :: is_valid_jump_path(path, nums))
{
  var n := |nums|;
  var reach := 0;
  var i := 0;
  ghost var wit: seq<seq<int>> := seq(n, j => [0]);
  while i < n && i <= reach
    invariant 0 <= i <= n
    invariant i <= reach + 1
    invariant 0 <= reach
    invariant |wit| == n
    invariant witnessed(wit, nums, reach)
    invariant capped(nums, i, reach)
    decreases n - i
  {
    var r := i + nums[i];
    if r > reach {
      forall k | i < k <= r && k < n
        ensures path_to(wit[i] + [k], nums, k)
      {
        extend(wit[i], nums, i, k);
      }
      wit := seq(n, j requires 0 <= j < n => if reach < j <= r then wit[i] + [j] else wit[j]);
      reach := r;
    }
    i := i + 1;
  }
  if reach >= n - 1 {
    assert is_valid_jump_path(wit[n - 1], nums);
  } else {
    forall p: seq<int> | is_valid_jump_path(p, nums)
      ensures false
    {
      stuck(nums, i, reach, p, |p| - 1);
    }
  }
  reachable := reach >= n - 1;
}
