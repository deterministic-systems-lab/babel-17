//== preamble
ghost function count7_r(x: int): int
  requires x >= 0
  decreases x
{
  if x < 10
  then (if x % 10 == 7 then 1 else 0)
  else (if x % 10 == 7 then 1 else 0) + count7_r(x / 10)
}

ghost function sum(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum(s[1..])
}
//== signature
method fizz_buzz(n: i64) returns (result: i64)
  requires n >= 0
  requires n <= 998
  ensures result >= 0
  ensures result == sum(seq(n, (i: nat) => if i % 11 == 0 || i % 13 == 0 then count7_r(i) else 0))
//== solution
// count7_r compiled, in the same form
function count7(x: int): int
  requires x >= 0
  ensures count7(x) == count7_r(x)
  ensures 0 <= count7(x) <= x
  decreases x
{
  if x < 10
  then (if x % 10 == 7 then 1 else 0)
  else (if x % 10 == 7 then 1 else 0) + count7(x / 10)
}

ghost function term(i: int): int
  requires i >= 0
{
  if i % 11 == 0 || i % 13 == 0 then count7_r(i) else 0
}

lemma sum_append(s: seq<int>, x: int)
  ensures sum(s + [x]) == sum(s) + x
  decreases |s|
{
  if |s| > 0 {
    assert (s + [x])[1..] == s[1..] + [x];
    sum_append(s[1..], x);
  }
}

method fizz_buzz(n: i64) returns (result: i64)
  requires n >= 0
  requires n <= 998
  ensures result >= 0
  ensures result == sum(seq(n, (i: nat) => if i % 11 == 0 || i % 13 == 0 then count7_r(i) else 0))
{
  var r := 0;
  var k := 0;
  ghost var done: seq<int> := [];
  while k < n
    invariant 0 <= k <= n
    invariant 0 <= r <= 1000 * k
    invariant |done| == k
    invariant forall i: int :: 0 <= i < k ==> done[i] == term(i)
    invariant r == sum(done)
    decreases n - k
  {
    var c := if k % 11 == 0 || k % 13 == 0 then count7(k) else 0;
    sum_append(done, c);
    done := done + [c];
    r := r + c;
    k := k + 1;
  }
  assert done == seq(n, (i: nat) => if i % 11 == 0 || i % 13 == 0 then count7_r(i) else 0);
  result := r;
}
