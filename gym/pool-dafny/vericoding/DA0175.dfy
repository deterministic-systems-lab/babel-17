//== preamble
ghost predicate possible(n: int, food_types: seq<int>, days: int)
  requires n >= 0
  requires days >= 0
  requires forall i: int :: 0 <= i && i < |food_types| ==> food_types[i] >= 1
{
  if days == 0 then true else count_total_participants(food_types, days, 1) >= n
}

ghost function count_total_participants(food_types: seq<int>, days: int, current_type: int): int
  requires days >= 0
  requires current_type >= 1
  decreases 101 - current_type
{
  if current_type > 100 then 0
  else (if days > 0 then count_packages(food_types, current_type) / days else 0) + count_total_participants(food_types, days, current_type + 1)
}

ghost function count_packages(food_types: seq<int>, target_type: int): int
  requires target_type >= 1
  decreases |food_types|
{
  if |food_types| == 0 then 0
  else if food_types[0] == target_type then 1 + count_packages(food_types[1..], target_type)
  else count_packages(food_types[1..], target_type)
}
//== signature
method solve(n: i64, food_types: vec<i64>, m: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  requires forall i: int :: 0 <= i && i < |food_types| ==> 1 <= food_types[i] && food_types[i] <= 100
  requires 1 <= m
  requires m <= 100
  requires |food_types| == m
  ensures result >= 0
  ensures result <= m
  ensures result > 0 ==> possible(n, food_types, result)
  ensures !possible(n, food_types, result + 1)
  ensures forall d: int :: d > result && d <= m ==> !possible(n, food_types, d)
//== solution
lemma cp_bound(s: seq<int>, t: int)
  requires t >= 1
  ensures 0 <= count_packages(s, t) <= |s|
  decreases |s|
{
  if |s| > 0 {
    cp_bound(s[1..], t);
  }
}

lemma ctp_zero(s: seq<int>, d: int, t: int)
  requires d > |s|
  requires t >= 1
  ensures count_total_participants(s, d, t) == 0
  decreases 101 - t
{
  if t <= 100 {
    cp_bound(s, t);
    ctp_zero(s, d, t + 1);
    var c := count_packages(s, t);
    assert c / d == 0;
  }
}

method solve(n: i64, food_types: vec<i64>, m: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  requires forall i: int :: 0 <= i && i < |food_types| ==> 1 <= food_types[i] && food_types[i] <= 100
  requires 1 <= m
  requires m <= 100
  requires |food_types| == m
  ensures result >= 0
  ensures result <= m
  ensures result > 0 ==> possible(n, food_types, result)
  ensures !possible(n, food_types, result + 1)
  ensures forall d: int :: d > result && d <= m ==> !possible(n, food_types, d)
{
  ctp_zero(food_types, m + 1, 1);
  var d: int := m;
  while d > 0
    invariant 0 <= d <= m
    invariant forall e: int :: e > d && e <= m ==> !possible(n, food_types, e)
    decreases d
  {
    var tot := 0;
    var t := 100;
    while t >= 1
      invariant 0 <= t <= 100
      invariant tot == count_total_participants(food_types, d, t + 1)
      decreases t
    {
      var c := 0;
      var i := m;
      while i > 0
        invariant 0 <= i <= m
        invariant c == count_packages(food_types[i..], t)
        decreases i
      {
        assert food_types[i - 1..][1..] == food_types[i..];
        if food_types[i - 1] == t {
          c := c + 1;
        }
        i := i - 1;
      }
      assert food_types[0..] == food_types;
      tot := c / d + tot;
      t := t - 1;
    }
    if tot >= n {
      return d;
    }
    d := d - 1;
  }
  return 0;
}
