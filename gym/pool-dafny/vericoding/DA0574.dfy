//== preamble
ghost function process_array(s: seq<int>, a: seq<int>, k: seq<int>, index: int): seq<int>
  requires |s| == 7 && |k| == 6
  requires 0 <= index && index <= |a|
  requires forall i: int :: 0 <= i < |a| ==> a[i] in {4, 8, 15, 16, 23, 42}
  requires k == [4, 8, 15, 16, 23, 42]
  requires forall i: int :: 0 <= i < 7 ==> s[i] >= 0
  decreases |a| - index
{
  if index == |a|
  then s
  else process_array(update_state(s, a[index], k), a, k, index + 1)
}

ghost function update_state(s: seq<int>, ai: int, k: seq<int>): seq<int>
  requires |s| == 7 && |k| == 6
  requires ai in {4, 8, 15, 16, 23, 42}
  requires k == [4, 8, 15, 16, 23, 42]
  requires forall i: int :: 0 <= i < 7 ==> s[i] >= 0
  // added: process_array's call on update_state's result needs these, proved from the body
  ensures |update_state(s, ai, k)| == 7
  ensures forall i: int :: 0 <= i < 7 ==> update_state(s, ai, k)[i] >= 0
{
  if ai == k[5] && s[5] > 0 then seq_update(seq_update(s, 6, s[6] + 1), 5, s[5] - 1)
  else if ai == k[4] && s[4] > 0 then seq_update(seq_update(s, 5, s[5] + 1), 4, s[4] - 1)
  else if ai == k[3] && s[3] > 0 then seq_update(seq_update(s, 4, s[4] + 1), 3, s[3] - 1)
  else if ai == k[2] && s[2] > 0 then seq_update(seq_update(s, 3, s[3] + 1), 2, s[2] - 1)
  else if ai == k[1] && s[1] > 0 then seq_update(seq_update(s, 2, s[2] + 1), 1, s[1] - 1)
  else if ai == k[0] && s[0] > 0 then seq_update(seq_update(s, 1, s[1] + 1), 0, s[0] - 1)
  else s
}

ghost function number_of_complete_subsequences(n: int, a: seq<int>): int
  requires n >= 0
  requires |a| == n
  requires forall i: int :: 0 <= i < |a| ==> a[i] in {4, 8, 15, 16, 23, 42}
{
  if 6 < |process_array([n, 0, 0, 0, 0, 0, 0], a, [4, 8, 15, 16, 23, 42], 0)|
  then process_array([n, 0, 0, 0, 0, 0, 0], a, [4, 8, 15, 16, 23, 42], 0)[6]
  else 0
}
//== signature
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires n >= 0
  requires |a| == n
  requires forall i: int :: 0 <= i < |a| ==> a[i] in {4, 8, 15, 16, 23, 42}
  ensures 0 <= result
  ensures result <= n
  ensures result == n - 6 * number_of_complete_subsequences(n, a)
//== solution
lemma upd_eq(s: seq<int>, i: int, e: int)
  requires 0 <= i < |s|
  ensures seq_update(s, i, e) == s[i := e]
{
}

method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires n >= 0
  requires |a| == n
  requires forall i: int :: 0 <= i < |a| ==> a[i] in {4, 8, 15, 16, 23, 42}
  ensures 0 <= result
  ensures result <= n
  ensures result == n - 6 * number_of_complete_subsequences(n, a)
{
  ghost var kk := [4, 8, 15, 16, 23, 42];
  ghost var init: seq<int> := [n, 0, 0, 0, 0, 0, 0];
  var st: seq<int> := [n, 0, 0, 0, 0, 0, 0];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |st| == 7
    invariant forall j: int :: 0 <= j < 7 ==> st[j] >= 0
    invariant st[0] + st[1] + st[2] + st[3] + st[4] + st[5] + st[6] == n
    invariant st[1] + 2 * st[2] + 3 * st[3] + 4 * st[4] + 5 * st[5] + 6 * st[6] <= i
    invariant process_array(init, a, kk, 0) == process_array(st, a, kk, i)
    decreases n - i
  {
    var x := a[i];
    ghost var s0 := st;
    if x == 42 && st[5] > 0 {
      upd_eq(st, 6, st[6] + 1);
      upd_eq(st[6 := st[6] + 1], 5, st[5] - 1);
      st := st[6 := st[6] + 1][5 := st[5] - 1];
    } else if x == 23 && st[4] > 0 {
      upd_eq(st, 5, st[5] + 1);
      upd_eq(st[5 := st[5] + 1], 4, st[4] - 1);
      st := st[5 := st[5] + 1][4 := st[4] - 1];
    } else if x == 16 && st[3] > 0 {
      upd_eq(st, 4, st[4] + 1);
      upd_eq(st[4 := st[4] + 1], 3, st[3] - 1);
      st := st[4 := st[4] + 1][3 := st[3] - 1];
    } else if x == 15 && st[2] > 0 {
      upd_eq(st, 3, st[3] + 1);
      upd_eq(st[3 := st[3] + 1], 2, st[2] - 1);
      st := st[3 := st[3] + 1][2 := st[2] - 1];
    } else if x == 8 && st[1] > 0 {
      upd_eq(st, 2, st[2] + 1);
      upd_eq(st[2 := st[2] + 1], 1, st[1] - 1);
      st := st[2 := st[2] + 1][1 := st[1] - 1];
    } else if x == 4 && st[0] > 0 {
      upd_eq(st, 1, st[1] + 1);
      upd_eq(st[1 := st[1] + 1], 0, st[0] - 1);
      st := st[1 := st[1] + 1][0 := st[0] - 1];
    }
    assert st == update_state(s0, x, kk);
    assert process_array(s0, a, kk, i) == process_array(st, a, kk, i + 1);
    i := i + 1;
  }
  assert process_array(st, a, kk, n) == st;
  result := n - 6 * st[6];
}
