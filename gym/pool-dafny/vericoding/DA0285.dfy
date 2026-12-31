//== preamble
ghost function min_time_to_complete(n: int, tasks: seq<int>, current_pos: int, task_index: int): int
  requires n >= 2
  requires forall i: int :: 0 <= i && i < |tasks| ==> 1 <= tasks[i] && tasks[i] <= n
  requires 1 <= current_pos && current_pos <= n
  requires 0 <= task_index && task_index < |tasks|
{
  if tasks[task_index] >= current_pos
  then tasks[task_index] - current_pos
  else (n - current_pos) + tasks[task_index]
}

ghost function total_time(n: int, tasks: seq<int>, k: int): int
  requires n >= 2
  requires forall i: int :: 0 <= i && i < |tasks| ==> 1 <= tasks[i] && tasks[i] <= n
  requires 0 <= k && k <= |tasks|
  decreases k
{
  if k == 0
  then 0
  else total_time(n, tasks, k - 1) + min_time_to_complete(n, tasks, if k == 1 then 1 else tasks[k - 2], k - 1)
}
//== signature
method solve(n: i64, tasks: vec<i64>, m: i64) returns (result: i64)
  requires n >= 2
  requires forall i: int :: 0 <= i && i < |tasks| ==> 1 <= tasks[i] && tasks[i] <= n
  requires m >= 1
  requires |tasks| == m
  requires forall i: int {:trigger total_time(n, tasks, i + 1)} :: 0 <= i && i < m ==> in_i64(total_time(n, tasks, i + 1))
  ensures result >= 0
  ensures m > 0 ==> result >= tasks[m - 1] - 1
  ensures result <= (m - 1) * n + tasks[m - 1] - 1
  ensures result == total_time(n, tasks, m)
//== solution
method solve(n: i64, tasks: vec<i64>, m: i64) returns (result: i64)
  requires n >= 2
  requires forall i: int :: 0 <= i && i < |tasks| ==> 1 <= tasks[i] && tasks[i] <= n
  requires m >= 1
  requires |tasks| == m
  requires forall i: int {:trigger total_time(n, tasks, i + 1)} :: 0 <= i && i < m ==> in_i64(total_time(n, tasks, i + 1))
  ensures result >= 0
  ensures m > 0 ==> result >= tasks[m - 1] - 1
  ensures result <= (m - 1) * n + tasks[m - 1] - 1
  ensures result == total_time(n, tasks, m)
{
  var pos := 1;
  var acc: int := 0;
  var i := 0;
  while i < m
    invariant 0 <= i <= m
    invariant 1 <= pos <= n
    invariant pos == (if i == 0 then 1 else tasks[i - 1])
    invariant acc == total_time(n, tasks, i)
    invariant acc >= 0
    invariant i > 0 ==> acc >= pos - 1
    invariant i > 0 ==> acc <= (i - 1) * n + pos - 1
  {
    var target := tasks[i];
    var t := if target >= pos then target - pos else (n - pos) + target;
    assert t == min_time_to_complete(n, tasks, pos, i);
    assert total_time(n, tasks, i + 1) == total_time(n, tasks, i) + min_time_to_complete(n, tasks, pos, i);
    assert i * n == (i - 1) * n + n;
    acc := acc + t;
    pos := target;
    i := i + 1;
  }
  ghost var last := m - 1;
  assert in_i64(total_time(n, tasks, last + 1));
  result := acc;
}
