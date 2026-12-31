//== preamble
ghost function digits_sum_pos(n: int): int
  requires n >= 0
  decreases n
{
  if n < 10 then n else digits_sum_pos(n / 10) + n % 10
}

ghost function digits_sum(n: int): int
{
  if n < 0 then digits_sum_pos(-n) else digits_sum_pos(n)
}

ghost function with_sum(s: seq<int>, d: int): seq<int>
  decreases |s|
{
  if |s| == 0 then []
  else if digits_sum(s[|s| - 1]) == d then with_sum(s[..|s| - 1], d) + [s[|s| - 1]]
  else with_sum(s[..|s| - 1], d)
}
//== signature
method order_by_points(s: vec<i64>) returns (sorted_seq: vec<i64>)
  ensures forall i: int, j: int :: 0 <= i < j < |sorted_seq| ==> digits_sum(sorted_seq[i]) <= digits_sum(sorted_seq[j])
  ensures |sorted_seq| == |s|
  ensures multiset(s) == multiset(sorted_seq)
  ensures forall i: int :: 0 <= i < |s| ==> with_sum(sorted_seq, digits_sum(s[i])) == with_sum(s, digits_sum(s[i]))
//== solution
function dsp(n: int): int
  requires n >= 0
  ensures dsp(n) == digits_sum_pos(n)
  decreases n
{
  if n < 10 then n else dsp(n / 10) + n % 10
}

function ds(n: int): int
  ensures ds(n) == digits_sum(n)
{
  if n < 0 then dsp(-n) else dsp(n)
}

lemma with_sum_concat(a: seq<int>, b: seq<int>, d: int)
  ensures with_sum(a + b, d) == with_sum(a, d) + with_sum(b, d)
  decreases |b|
{
  if |b| == 0 {
    assert a + b == a;
  } else {
    var b0 := b[..|b| - 1];
    assert (a + b)[..|a + b| - 1] == a + b0;
    assert (a + b)[|a + b| - 1] == b[|b| - 1];
    with_sum_concat(a, b0, d);
  }
}

lemma with_sum_pair(x: int, y: int, d: int)
  requires digits_sum(x) != digits_sum(y)
  ensures with_sum([x, y], d) == with_sum([y, x], d)
{
  assert [x, y][..1] == [x];
  assert [y, x][..1] == [y];
  assert [x][..0] == [];
  assert [y][..0] == [];
}

lemma swap_keeps(v: seq<int>, j: int, d: int)
  requires 0 < j < |v|
  requires digits_sum(v[j - 1]) != digits_sum(v[j])
  ensures with_sum(v[j - 1 := v[j]][j := v[j - 1]], d) == with_sum(v, d)
{
  var p, q := v[..j - 1], v[j + 1..];
  assert v == p + [v[j - 1], v[j]] + q;
  assert v[j - 1 := v[j]][j := v[j - 1]] == p + [v[j], v[j - 1]] + q;
  with_sum_concat(p + [v[j - 1], v[j]], q, d);
  with_sum_concat(p, [v[j - 1], v[j]], d);
  with_sum_concat(p + [v[j], v[j - 1]], q, d);
  with_sum_concat(p, [v[j], v[j - 1]], d);
  with_sum_pair(v[j - 1], v[j], d);
}

method order_by_points(s: vec<i64>) returns (sorted_seq: vec<i64>)
  ensures forall i: int, j: int :: 0 <= i < j < |sorted_seq| ==> digits_sum(sorted_seq[i]) <= digits_sum(sorted_seq[j])
  ensures |sorted_seq| == |s|
  ensures multiset(s) == multiset(sorted_seq)
  ensures forall i: int :: 0 <= i < |s| ==> with_sum(sorted_seq, digits_sum(s[i])) == with_sum(s, digits_sum(s[i]))
{
  // insertion sort by digit sum, swapping only neighbours whose digit sums differ, so it's stable
  var n := |s|;
  var v := s;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |v| == n
    invariant multiset(v) == multiset(s)
    invariant forall p: int, q: int :: 0 <= p < q < i ==> digits_sum(v[p]) <= digits_sum(v[q])
    invariant forall d: int :: with_sum(v, d) == with_sum(s, d)
    decreases n - i
  {
    var j := i;
    while j > 0 && ds(v[j - 1]) > ds(v[j])
      invariant 0 <= j <= i
      invariant |v| == n
      invariant multiset(v) == multiset(s)
      invariant forall p: int, q: int :: 0 <= p < q <= i && q != j ==> digits_sum(v[p]) <= digits_sum(v[q])
      invariant forall q: int :: j < q <= i ==> digits_sum(v[j]) <= digits_sum(v[q])
      invariant forall d: int :: with_sum(v, d) == with_sum(s, d)
      decreases j
    {
      forall d: int
        ensures with_sum(v[j - 1 := v[j]][j := v[j - 1]], d) == with_sum(v, d)
      {
        swap_keeps(v, j, d);
      }
      v := v[j - 1 := v[j]][j := v[j - 1]];
      j := j - 1;
    }
    i := i + 1;
  }
  sorted_seq := v;
}
