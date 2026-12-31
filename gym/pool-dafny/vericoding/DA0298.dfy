//== preamble
ghost function index_of(s: seq<int>, x: int): int
  decreases |s|
{
  if |s| == 0 then 0 else if s[0] == x then 0 else 1 + index_of(s[1..], x)
}

ghost function count_records_from_index(s: seq<int>, i: int, max_so_far: int): int
  requires 0 <= i && i <= |s|
  decreases |s| - i
{
  if i >= |s|
  then 0
  else if s[i] > max_so_far
  then 1 + count_records_from_index(s, i + 1, s[i])
  else count_records_from_index(s, i + 1, max_so_far)
}

ghost function count_records(s: seq<int>): int
{
  if |s| == 0 then 0 else 1 + count_records_from_index(s, 1, s[0])
}

ghost function without(p: seq<int>, r: int): seq<int>
  requires |p| >= 1
{
  // the lambda's requires states the range seq gives i, where B17's seq-build evaluates it
  seq(|p| - 1, i requires 0 <= i < |p| - 1 => if r <= i then p[i + 1] else p[i])
}

ghost function count_records_after_removal(p: seq<int>, to_remove: int): int
  requires forall i: int :: 0 <= i && i < |p| ==> 1 <= p[i] && p[i] <= |p|
  requires forall i: int, j: int :: (0 <= i && i < j) && j < |p| ==> p[i] != p[j]
  requires to_remove in p
{
  count_records(without(p, index_of(p, to_remove)))
}
//== signature
method solve(p: vec<i64>, n: i64) returns (result: i64)
  requires |p| == n
  requires n >= 1
  requires forall i: int :: 0 <= i && i < n ==> 1 <= p[i] && p[i] <= n
  requires forall i: int, j: int :: (0 <= i && i < j) && j < n ==> p[i] != p[j]
  ensures 1 <= result
  ensures result <= n
  ensures result in p
  ensures forall x: int :: x in p ==> count_records_after_removal(p, result) >= count_records_after_removal(p, x)
  ensures forall x: int :: x in p && count_records_after_removal(p, x) == count_records_after_removal(p, result) ==> result <= x
//== solution
lemma index_at(s: seq<int>, r: int)
  requires 0 <= r < |s|
  requires forall t: int :: 0 <= t < r ==> s[t] != s[r]
  ensures index_of(s, s[r]) == r
  decreases r
{
  if r > 0 {
    assert s[1..][r - 1] == s[r];
    index_at(s[1..], r - 1);
  }
}

lemma cra_at(p: seq<int>, r: int)
  requires forall i: int :: 0 <= i && i < |p| ==> 1 <= p[i] && p[i] <= |p|
  requires forall i: int, j: int :: (0 <= i && i < j) && j < |p| ==> p[i] != p[j]
  requires 0 <= r < |p|
  ensures p[r] in p
  ensures count_records_after_removal(p, p[r]) == count_records(without(p, r))
{
  index_at(p, r);
}

method records_without(p: seq<int>, r: int) returns (c: int)
  requires 0 <= r < |p|
  ensures c == count_records(without(p, r))
{
  ghost var w := without(p, r);
  var len_f := |p| - 1;
  if len_f == 0 {
    assert |w| == 0;
    return 0;
  }
  var mx := if r <= 0 then p[1] else p[0];
  assert mx == w[0];
  c := 1;
  var t := 1;
  while t < len_f
    invariant 1 <= t <= len_f
    invariant c + count_records_from_index(w, t, mx) == count_records(w)
    decreases len_f - t
  {
    var v := if r <= t then p[t + 1] else p[t];
    assert v == w[t];
    if v > mx {
      c := c + 1;
      mx := v;
    }
    t := t + 1;
  }
}

method solve(p: vec<i64>, n: i64) returns (result: i64)
  requires |p| == n
  requires n >= 1
  requires forall i: int :: 0 <= i && i < n ==> 1 <= p[i] && p[i] <= n
  requires forall i: int, j: int :: (0 <= i && i < j) && j < n ==> p[i] != p[j]
  ensures 1 <= result
  ensures result <= n
  ensures result in p
  ensures forall x: int :: x in p ==> count_records_after_removal(p, result) >= count_records_after_removal(p, x)
  ensures forall x: int :: x in p && count_records_after_removal(p, x) == count_records_after_removal(p, result) ==> result <= x
{
  var best_c := records_without(p, 0);
  cra_at(p, 0);
  result := p[0];
  ghost var bi := 0;
  var i := 1;
  while i < n
    invariant 1 <= i <= n
    invariant 0 <= bi < i
    invariant result == p[bi]
    invariant best_c == count_records_after_removal(p, result)
    invariant forall j: int :: 0 <= j < i ==> best_c >= count_records_after_removal(p, p[j])
    invariant forall j: int :: 0 <= j < i && count_records_after_removal(p, p[j]) == best_c ==> result <= p[j]
    decreases n - i
  {
    var c := records_without(p, i);
    cra_at(p, i);
    if c > best_c || (c == best_c && p[i] < result) {
      best_c := c;
      result := p[i];
      bi := i;
    }
    i := i + 1;
  }
  forall x: int | x in p
    ensures count_records_after_removal(p, result) >= count_records_after_removal(p, x)
    ensures count_records_after_removal(p, x) == count_records_after_removal(p, result) ==> result <= x
  {
    var j :| 0 <= j < |p| && p[j] == x;
  }
}
