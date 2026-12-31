//== preamble
ghost function rest_without(items: seq<int>, j: int): seq<int>
  requires 0 <= j && j < |items| - 1
{
  seq(|items| - 2, t requires 0 <= t < |items| - 2 => if t < j then items[t] else items[t + 1])
}

ghost predicate can_pack(items: seq<int>, k: int, s: int)
  decreases |items|
{
  if |items| == 0 then true
  else if k <= 0 then false
  else (items[|items| - 1] <= s && can_pack(items[..|items| - 1], k - 1, s))
       || (exists j: int ::
             (0 <= j && j < |items| - 1)
             && (items[j] + items[|items| - 1] <= s && can_pack(rest_without(items, j), k - 1, s)))
}
//== signature
method solve(l: vec<i64>, n: i64, k: i64) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |l| - 1) ==> l[i] <= l[i + 1]
  requires forall i: int :: (0 <= i && i < |l|) ==> l[i] >= 0
  requires |l| == n
  requires n >= 1
  requires k >= 1
  requires n <= 2 * k
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < n) ==> in_i64(l[i] + l[j])
  ensures result >= 0
  ensures can_pack(l, k, result)
  ensures !can_pack(l, k, result - 1)
//== solution
ghost predicate nonneg(s: seq<int>)
{
  forall i: int :: (0 <= i && i < |s|) ==> s[i] >= 0
}

ghost predicate pairs_ok(items: seq<int>, k: int, s: int)
{
  forall i: int :: ((0 <= i && i < |items| - k) && |items| <= 2 * k) ==> items[i] + items[2 * (|items| - k) - 1 - i] <= s
}

lemma adj_le(s: seq<int>, i: int, j: int)
  requires forall t: int :: 0 <= t < |s| - 1 ==> s[t] <= s[t + 1]
  requires 0 <= i <= j < |s|
  ensures s[i] <= s[j]
  decreases j - i
{
  if i < j {
    adj_le(s, i, j - 1);
  }
}

lemma adj_all(s: seq<int>)
  requires forall t: int :: 0 <= t < |s| - 1 ==> s[t] <= s[t + 1]
  ensures sorted(s)
{
  forall i: int, j: int | 0 <= i < j < |s|
    ensures s[i] <= s[j]
  {
    adj_le(s, i, j);
  }
}

lemma take_facts(items: seq<int>)
  requires sorted(items) && nonneg(items) && |items| >= 1
  ensures |items[..|items| - 1]| == |items| - 1
  ensures sorted(items[..|items| - 1])
  ensures nonneg(items[..|items| - 1])
{
}

lemma rest_facts(items: seq<int>, j: int)
  requires sorted(items) && nonneg(items) && 0 <= j < |items| - 1
  ensures |rest_without(items, j)| == |items| - 2
  ensures sorted(rest_without(items, j))
  ensures nonneg(rest_without(items, j))
{
  var r := rest_without(items, j);
  forall a: int, b: int | 0 <= a < b < |r|
    ensures r[a] <= r[b]
  {
    var x := if a < j then a else a + 1;
    var y := if b < j then b else b + 1;
    assert r[a] == items[x] && r[b] == items[y] && x < y;
  }
}

lemma lower_pair(items: seq<int>, j: int, k: int, s: int, i: int)
  requires sorted(items) && |items| >= 3 && 0 <= j < |items| - 1
  requires items[j] + items[|items| - 1] <= s
  requires |items| - 2 <= 2 * (k - 1)
  requires pairs_ok(rest_without(items, j), k - 1, s)
  requires 0 <= i < |items| - k
  ensures items[i] + items[2 * (|items| - k) - 1 - i] <= s
{
  var r := rest_without(items, j);
  assert |r| == |items| - 2;
  if j >= i {
    assert items[i] <= items[j];
    assert items[2 * (|items| - k) - 1 - i] <= items[|items| - 1];
  } else {
    assert r[i - 1] == items[i];
    assert r[2 * (|items| - k) - 2 - i] == items[2 * (|items| - k) - 1 - i];
    assert 2 * (|r| - (k - 1)) - 1 - (i - 1) == 2 * (|items| - k) - 2 - i;
  }
}

lemma lower_alone(items: seq<int>, k: int, s: int, i: int)
  requires |items| >= 2 && |items| - 1 <= 2 * (k - 1)
  requires pairs_ok(items[..|items| - 1], k - 1, s)
  requires 0 <= i < |items| - k
  ensures items[i] + items[2 * (|items| - k) - 1 - i] <= s
{
  var p := items[..|items| - 1];
  assert 2 * (|p| - (k - 1)) - 1 - i == 2 * (|items| - k) - 1 - i;
  assert p[i] == items[i];
  assert p[2 * (|items| - k) - 1 - i] == items[2 * (|items| - k) - 1 - i];
}

lemma lower(items: seq<int>, k: int, s: int)
  requires sorted(items) && nonneg(items) && |items| >= 1 && can_pack(items, k, s)
  ensures |items| <= 2 * k
  ensures items[|items| - 1] <= s
  ensures pairs_ok(items, k, s)
  decreases |items|
{
  assert k >= 1;
  if items[|items| - 1] <= s && can_pack(items[..|items| - 1], k - 1, s) {
    if |items| >= 2 {
      take_facts(items);
      lower(items[..|items| - 1], k - 1, s);
      forall i: int | (0 <= i && i < |items| - k) && |items| <= 2 * k
        ensures items[i] + items[2 * (|items| - k) - 1 - i] <= s
      {
        lower_alone(items, k, s, i);
      }
    }
  } else {
    var j :| (0 <= j && j < |items| - 1)
             && (items[j] + items[|items| - 1] <= s && can_pack(rest_without(items, j), k - 1, s));
    assert items[j] >= 0;
    if |items| >= 3 {
      rest_facts(items, j);
      lower(rest_without(items, j), k - 1, s);
      forall i: int | (0 <= i && i < |items| - k) && |items| <= 2 * k
        ensures items[i] + items[2 * (|items| - k) - 1 - i] <= s
      {
        lower_pair(items, j, k, s, i);
      }
    }
  }
}

lemma upper_alone(items: seq<int>, k: int, s: int, i: int)
  requires |items| >= 1 && |items| < 2 * k && pairs_ok(items, k, s)
  requires 0 <= i < (|items| - 1) - (k - 1)
  ensures items[..|items| - 1][i] + items[..|items| - 1][2 * ((|items| - 1) - (k - 1)) - 1 - i] <= s
{
  assert items[i] + items[2 * (|items| - k) - 1 - i] <= s;
}

lemma upper_pair(items: seq<int>, k: int, s: int, i: int)
  requires |items| >= 2 && |items| == 2 * k && pairs_ok(items, k, s)
  requires 0 <= i < (|items| - 2) - (k - 1)
  ensures rest_without(items, 0)[i] + rest_without(items, 0)[2 * ((|items| - 2) - (k - 1)) - 1 - i] <= s
{
  assert items[i + 1] + items[2 * (|items| - k) - 1 - (i + 1)] <= s;
  assert rest_without(items, 0)[i] == items[i + 1];
  assert rest_without(items, 0)[2 * ((|items| - 2) - (k - 1)) - 1 - i] == items[2 * (|items| - k) - 1 - (i + 1)];
}

lemma upper(items: seq<int>, k: int, s: int)
  requires sorted(items) && nonneg(items) && |items| <= 2 * k
  requires |items| >= 1 ==> items[|items| - 1] <= s
  requires pairs_ok(items, k, s)
  ensures can_pack(items, k, s)
  decreases |items|
{
  if |items| == 0 {
  } else if |items| < 2 * k {
    var p := items[..|items| - 1];
    take_facts(items);
    if |items| >= 2 {
      assert items[|items| - 2] <= items[|items| - 1];
    }
    forall i: int | (0 <= i && i < |p| - (k - 1)) && |p| <= 2 * (k - 1)
      ensures p[i] + p[2 * (|p| - (k - 1)) - 1 - i] <= s
    {
      upper_alone(items, k, s, i);
    }
    upper(p, k - 1, s);
  } else {
    var r := rest_without(items, 0);
    rest_facts(items, 0);
    assert items[0] + items[2 * (|items| - k) - 1 - 0] <= s;
    if |items| >= 3 {
      assert items[1] + items[2 * (|items| - k) - 1 - 1] <= s;
      assert r[|items| - 3] == items[|items| - 2];
    }
    forall i: int | (0 <= i && i < |r| - (k - 1)) && |r| <= 2 * (k - 1)
      ensures r[i] + r[2 * (|r| - (k - 1)) - 1 - i] <= s
    {
      upper_pair(items, k, s, i);
    }
    upper(r, k - 1, s);
    assert (0 <= 0 && 0 < |items| - 1) && (items[0] + items[|items| - 1] <= s && can_pack(r, k - 1, s));
  }
}

lemma not_pack(items: seq<int>, k: int, s: int, w: int)
  requires sorted(items) && nonneg(items) && |items| >= 1
  requires (w == -1 && items[|items| - 1] > s)
           || ((0 <= w && w < |items| - k && |items| <= 2 * k) && items[w] + items[2 * (|items| - k) - 1 - w] > s)
  ensures !can_pack(items, k, s)
{
  if can_pack(items, k, s) {
    lower(items, k, s);
  }
}

method solve(l: vec<i64>, n: i64, k: i64) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |l| - 1) ==> l[i] <= l[i + 1]
  requires forall i: int :: (0 <= i && i < |l|) ==> l[i] >= 0
  requires |l| == n
  requires n >= 1
  requires k >= 1
  requires n <= 2 * k
  requires forall i: int, j: int :: ((0 <= i && i < j) && j < n) ==> in_i64(l[i] + l[j])
  ensures result >= 0
  ensures can_pack(l, k, result)
  ensures !can_pack(l, k, result - 1)
{
  adj_all(l);
  var m := if n > k then n - k else 0;
  var best: int := l[n - 1];
  ghost var w := -1;
  var i := 0;
  while i < m
    invariant 0 <= i <= m
    invariant best >= l[n - 1]
    invariant forall t: int :: 0 <= t < i ==> best >= l[t] + l[2 * m - 1 - t]
    invariant -1 <= w < i
    invariant best == (if w == -1 then l[n - 1] else l[w] + l[2 * m - 1 - w])
    decreases m - i
  {
    var v := l[i] + l[2 * m - 1 - i];
    if v > best {
      best := v;
      w := i;
    }
    i := i + 1;
  }
  assert pairs_ok(l, k, best);
  upper(l, k, best);
  not_pack(l, k, best - 1, w);
  if w >= 0 {
    assert in_i64(l[w] + l[2 * m - 1 - w]);
  }
  result := best;
}
