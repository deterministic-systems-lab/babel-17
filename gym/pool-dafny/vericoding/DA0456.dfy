//== preamble
ghost predicate is_valid_beautiful_arrangement(arrangement: seq<int>, sizes: seq<int>)
  requires forall i: int :: 0 <= i && i < |arrangement| ==> 1 <= arrangement[i] && arrangement[i] <= |sizes|
{
  (((|arrangement| >= 1
     && (forall i: int, j: int :: (0 <= i && i < j) && j < |arrangement| ==> arrangement[i] != arrangement[j]))
    && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> arrangement[i] < arrangement[i + 1]))
   && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> arrangement[i + 1] % arrangement[i] == 0))
  && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> sizes[arrangement[i] - 1] < sizes[arrangement[i + 1] - 1])
}
//== signature
method solve(n: i64, sizes: vec<i64>) returns (result: i64)
  requires n >= 1
  requires |sizes| == n
  requires forall i: int :: 0 <= i && i < n ==> sizes[i] >= 1
  ensures 1 <= result
  ensures result <= n
  ensures forall arrangement: seq<int> :: (((|arrangement| <= |sizes| && (forall i: int :: 0 <= i && i < |arrangement| ==> 1 <= arrangement[i] && arrangement[i] <= |sizes|)) && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> arrangement[i] < arrangement[i + 1])) && is_valid_beautiful_arrangement(arrangement, sizes)) ==> |arrangement| <= result
  ensures exists arrangement: seq<int> :: (((|arrangement| <= |sizes| && (forall i: int :: 0 <= i && i < |arrangement| ==> 1 <= arrangement[i] && arrangement[i] <= |sizes|)) && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> arrangement[i] < arrangement[i + 1])) && is_valid_beautiful_arrangement(arrangement, sizes)) && |arrangement| == result
//== solution
ghost predicate guard(s: seq<int>, sizes: seq<int>)
{
  ((|s| <= |sizes| && (forall p: int :: 0 <= p && p < |s| ==> 1 <= s[p] && s[p] <= |sizes|)) && (forall p: int :: 0 <= p && p < |s| - 1 ==> s[p] < s[p + 1])) && is_valid_beautiful_arrangement(s, sizes)
}

// the longest arrangement ending at a whose model before a is below j
ghost function most(sizes: seq<int>, a: int, j: int): int
  requires 1 <= j <= a <= |sizes|
  decreases a + j
{
  if j == 1 then
    1
  else if (a % (j - 1) == 0 && sizes[j - 2] < sizes[a - 1]) && most(sizes, j - 1, j - 1) + 1 > most(sizes, a, j - 1) then
    most(sizes, j - 1, j - 1) + 1
  else
    most(sizes, a, j - 1)
}

lemma most_range(sizes: seq<int>, a: int, j: int)
  requires 1 <= j <= a <= |sizes|
  ensures 1 <= most(sizes, a, j) <= a
  decreases a + j
{
  if j > 1 {
    most_range(sizes, j - 1, j - 1);
    most_range(sizes, a, j - 1);
  }
}

lemma most_ge(sizes: seq<int>, a: int, j: int, b: int)
  requires 1 <= b < j && j <= a <= |sizes|
  requires a % b == 0
  requires sizes[b - 1] < sizes[a - 1]
  ensures most(sizes, a, j) >= most(sizes, b, b) + 1
  decreases j
{
  if j > b + 1 {
    most_ge(sizes, a, j - 1, b);
  }
}

lemma incr_all(s: seq<int>, r: int)
  requires forall p: int :: 0 <= p && p < |s| - 1 ==> s[p] < s[p + 1]
  requires 0 <= r < |s|
  ensures forall q: int :: 0 <= q && q < r ==> s[q] < s[r]
  decreases r
{
  if r > 0 {
    incr_all(s, r - 1);
  }
}

lemma prefix_valid(sizes: seq<int>, s: seq<int>)
  requires guard(s, sizes)
  requires |s| >= 2
  ensures guard(s[..|s| - 1], sizes)
{
}

lemma extend_valid(sizes: seq<int>, w: seq<int>, i: int)
  requires guard(w, sizes)
  requires 1 <= |w| < |sizes|
  requires 1 <= i <= |sizes|
  requires w[|w| - 1] < i
  requires i % w[|w| - 1] == 0
  requires sizes[w[|w| - 1] - 1] < sizes[i - 1]
  ensures guard(w + [i], sizes)
{
  incr_all(w, |w| - 1);
  var v := w + [i];
  assert forall p: int :: 0 <= p && p < |w| ==> v[p] == w[p];
  assert v[|w|] == i;
}

lemma single_valid(sizes: seq<int>, i: int)
  requires 1 <= i <= |sizes|
  ensures guard([i], sizes)
{
}

lemma most_upper(sizes: seq<int>, s: seq<int>)
  requires guard(s, sizes)
  requires |s| >= 1
  ensures |s| <= most(sizes, s[|s| - 1], s[|s| - 1])
  decreases |s|
{
  var a := s[|s| - 1];
  if |s| >= 2 {
    prefix_valid(sizes, s);
    var p := s[..|s| - 1];
    var b := s[|s| - 2];
    assert p[|p| - 1] == b;
    assert 1 <= b < a;
    assert a % b == 0;
    assert sizes[b - 1] < sizes[a - 1];
    most_upper(sizes, p);
    most_ge(sizes, a, a, b);
  } else {
    most_range(sizes, a, a);
  }
}

lemma most_wit(sizes: seq<int>, a: int, j: int)
  requires 1 <= j <= a <= |sizes|
  ensures exists s: seq<int> :: guard(s, sizes) && |s| >= 1 && s[|s| - 1] == a && |s| == most(sizes, a, j)
  decreases a + j
{
  if j == 1 {
    single_valid(sizes, a);
    assert guard([a], sizes) && |[a]| >= 1 && [a][0] == a && |[a]| == most(sizes, a, j);
  } else if (a % (j - 1) == 0 && sizes[j - 2] < sizes[a - 1]) && most(sizes, j - 1, j - 1) + 1 > most(sizes, a, j - 1) {
    most_wit(sizes, j - 1, j - 1);
    var w :| guard(w, sizes) && |w| >= 1 && w[|w| - 1] == j - 1 && |w| == most(sizes, j - 1, j - 1);
    most_range(sizes, j - 1, j - 1);
    extend_valid(sizes, w, a);
    var v := w + [a];
    assert guard(v, sizes) && |v| >= 1 && v[|v| - 1] == a && |v| == most(sizes, a, j);
  } else {
    most_wit(sizes, a, j - 1);
  }
}

method solve(n: i64, sizes: vec<i64>) returns (result: i64)
  requires n >= 1
  requires |sizes| == n
  requires forall i: int :: 0 <= i && i < n ==> sizes[i] >= 1
  ensures 1 <= result
  ensures result <= n
  ensures forall arrangement: seq<int> :: (((|arrangement| <= |sizes| && (forall i: int :: 0 <= i && i < |arrangement| ==> 1 <= arrangement[i] && arrangement[i] <= |sizes|)) && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> arrangement[i] < arrangement[i + 1])) && is_valid_beautiful_arrangement(arrangement, sizes)) ==> |arrangement| <= result
  ensures exists arrangement: seq<int> :: (((|arrangement| <= |sizes| && (forall i: int :: 0 <= i && i < |arrangement| ==> 1 <= arrangement[i] && arrangement[i] <= |sizes|)) && (forall i: int :: 0 <= i && i < |arrangement| - 1 ==> arrangement[i] < arrangement[i + 1])) && is_valid_beautiful_arrangement(arrangement, sizes)) && |arrangement| == result
{
  var dp: seq<int> := [];
  var best := 0;
  ghost var bi := 0;
  var k := 0;
  while k < n
    invariant 0 <= k <= n
    invariant |dp| == k
    invariant forall a: int :: 0 <= a && a < k ==> dp[a] == most(sizes, a + 1, a + 1)
    invariant forall a: int :: 0 <= a && a < k ==> dp[a] <= best
    invariant k == 0 ==> best == 0
    invariant k > 0 ==> 0 <= bi < k && dp[bi] == best
    decreases n - k
  {
    var i := k + 1;
    var cur := 1;
    var j := 1;
    while j < i
      invariant 1 <= j <= i
      invariant cur == most(sizes, i, j)
      decreases i - j
    {
      if i % j == 0 && sizes[j - 1] < sizes[i - 1] && dp[j - 1] + 1 > cur {
        cur := dp[j - 1] + 1;
      }
      j := j + 1;
    }
    dp := dp + [cur];
    if cur > best {
      best := cur;
      bi := k;
    }
    k := k + 1;
  }
  most_range(sizes, bi + 1, bi + 1);
  most_wit(sizes, bi + 1, bi + 1);
  ghost var w :| guard(w, sizes) && |w| >= 1 && w[|w| - 1] == bi + 1 && |w| == most(sizes, bi + 1, bi + 1);
  assert guard(w, sizes) && |w| == best;
  forall s: seq<int> | ((|s| <= |sizes| && (forall i: int :: 0 <= i && i < |s| ==> 1 <= s[i] && s[i] <= |sizes|)) && (forall i: int :: 0 <= i && i < |s| - 1 ==> s[i] < s[i + 1])) && is_valid_beautiful_arrangement(s, sizes)
    ensures |s| <= best
  {
    assert guard(s, sizes);
    most_upper(sizes, s);
    var x := s[|s| - 1];
    assert dp[x - 1] == most(sizes, x, x);
  }
  result := best;
}
