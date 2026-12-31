//== preamble
ghost predicate valid_input(n: int, friends: seq<int>)
{
  (n >= 1 && |friends| == n) && (forall i: int :: 0 <= i && i < |friends| ==> 1 <= friends[i] && friends[i] <= 5)
}

ghost function sum_sequence(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum_sequence(s[1..])
}

ghost predicate dima_cleans(n: int, friends: seq<int>, dima_fingers: int)
  requires valid_input(n, friends)
  requires 1 <= dima_fingers && dima_fingers <= 5
{
  (sum_sequence(friends) + dima_fingers) % (n + 1) == 1
}

ghost function count_valid_choices_helper(n: int, friends: seq<int>, finger_count: int): int
  requires valid_input(n, friends)
  requires 1 <= finger_count && finger_count <= 6
  decreases 6 - finger_count
{
  if finger_count > 5 then 0
  else if !dima_cleans(n, friends, finger_count) then 1 + count_valid_choices_helper(n, friends, finger_count + 1)
  else count_valid_choices_helper(n, friends, finger_count + 1)
}

ghost function count_valid_choices(n: int, friends: seq<int>): int
  requires valid_input(n, friends)
{
  count_valid_choices_helper(n, friends, 1)
}
//== signature
method solve(friends: vec<i64>, n: i64) returns (result: i64)
  requires |friends| == n
  requires n >= 1
  requires forall i: int :: 0 <= i && i < |friends| ==> 1 <= friends[i] && friends[i] <= 5
  requires in_i64(sum_sequence(friends) + 5)
  ensures 0 <= result
  ensures result <= 5
  ensures result == count_valid_choices(n, friends)
//== solution
method solve(friends: vec<i64>, n: i64) returns (result: i64)
  requires |friends| == n
  requires n >= 1
  requires forall i: int :: 0 <= i && i < |friends| ==> 1 <= friends[i] && friends[i] <= 5
  requires in_i64(sum_sequence(friends) + 5)
  ensures 0 <= result
  ensures result <= 5
  ensures result == count_valid_choices(n, friends)
{
  var s := 0;
  var i := n;
  while i > 0
    invariant 0 <= i <= n
    invariant s == sum_sequence(friends[i..])
    decreases i
  {
    assert friends[i - 1..][1..] == friends[i..];
    s := s + friends[i - 1];
    i := i - 1;
  }
  assert friends[0..] == friends;
  var count := 0;
  var d := 1;
  while d <= 5
    invariant 1 <= d <= 6
    invariant count + count_valid_choices_helper(n, friends, d) == count_valid_choices(n, friends)
    invariant 0 <= count < d
    decreases 6 - d
  {
    if (s + d) % (n + 1) != 1 {
      count := count + 1;
    }
    d := d + 1;
  }
  result := count;
}
