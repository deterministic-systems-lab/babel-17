//== preamble
ghost predicate valid_solution(n: int, m: seq<int>, dm: seq<int>)
{
  |dm| == n
  && ((forall i: int :: 0 <= i && i < |dm| ==> 1 <= dm[i] && (dm[i] <= n && dm[i] <= i + 1))
      && ((forall i: int :: 0 <= i && i < |dm| - 1 ==> dm[i] <= dm[i + 1] && dm[i + 1] <= dm[i] + 1)
          && (|m| == n && (forall i: int :: 0 <= i && i < n ==> dm[i] >= m[i] + 1))))
}

ghost function sum_below(m: seq<int>, dm: seq<int>): int
  requires |m| == |dm|
  decreases |m|
{
  if |m| == 0 then 0 else ((dm[0] - 1) - m[0]) + sum_below(m[1..], dm[1..])
}
//== signature
method solve(m: vec<i64>, n: i64) returns (result: i64)
  requires |m| == n
  requires n > 0
  requires n <= 3037000499
  requires forall i: int :: 0 <= i && i < n ==> 0 <= m[i] && m[i] < i + 1
  ensures result >= 0
  ensures exists dm: seq<int> :: valid_solution(n, m, dm) && sum_below(m, dm) == result
  ensures forall dm: seq<int> :: valid_solution(n, m, dm) ==> result <= sum_below(m, dm)
//== solution
function max2(a: int, b: int): int
{
  if a >= b then a else b
}

// f is the forward pass: f[0] = m[0] + 1, f[k] = max2(m[k] + 1, f[k - 1])
ghost predicate fwd(m: seq<int>, f: seq<int>, n: int)
{
  |f| == n && |m| == n
  && (n > 0 ==> f[0] == m[0] + 1)
  && forall k: int :: 0 < k < n ==> f[k] == max2(m[k] + 1, f[k - 1])
}

// g is the backward pass: g[n - 1] = f[n - 1], g[k] = max2(f[k], g[k + 1] - 1)
ghost predicate bwd(f: seq<int>, g: seq<int>, n: int)
{
  |f| == n && |g| == n
  && (n > 0 ==> g[n - 1] == f[n - 1])
  && forall k: int :: 0 <= k < n - 1 ==> g[k] == max2(f[k], g[k + 1] - 1)
}

lemma sum_step(m: seq<int>, t: seq<int>, j: int)
  requires |m| == |t| && 0 <= j < |m|
  ensures sum_below(m[j..], t[j..]) == ((t[j] - 1) - m[j]) + sum_below(m[j + 1..], t[j + 1..])
{
  assert m[j..][1..] == m[j + 1..];
  assert t[j..][1..] == t[j + 1..];
}

lemma sum_mono(m: seq<int>, a: seq<int>, b: seq<int>)
  requires |a| == |m| && |b| == |m|
  requires forall k: int :: 0 <= k < |m| ==> a[k] <= b[k]
  ensures sum_below(m, a) <= sum_below(m, b)
  decreases |m|
{
  if |m| > 0 {
    sum_mono(m[1..], a[1..], b[1..]);
  }
}

lemma above_f(n: int, m: seq<int>, f: seq<int>, dm: seq<int>, k: int)
  requires valid_solution(n, m, dm) && fwd(m, f, n) && 0 <= k < n
  ensures dm[k] >= f[k]
  decreases k
{
  assert dm[k] >= m[k] + 1;
  if k > 0 {
    assert f[k] == max2(m[k] + 1, f[k - 1]);
    above_f(n, m, f, dm, k - 1);
    assert dm[k - 1] <= dm[k];
  }
}

lemma above_g(n: int, m: seq<int>, f: seq<int>, g: seq<int>, dm: seq<int>, k: int)
  requires valid_solution(n, m, dm) && fwd(m, f, n) && bwd(f, g, n) && 0 <= k < n
  ensures dm[k] >= g[k]
  decreases n - k
{
  above_f(n, m, f, dm, k);
  if k < n - 1 {
    assert g[k] == max2(f[k], g[k + 1] - 1);
    above_g(n, m, f, g, dm, k + 1);
    assert dm[k + 1] <= dm[k] + 1;
  }
}

method forward(m: seq<int>, n: int) returns (f: seq<int>)
  requires |m| == n
  requires forall i: int :: 0 <= i < n ==> 0 <= m[i] < i + 1
  ensures fwd(m, f, n)
  ensures forall k: int :: 0 <= k < n ==> m[k] + 1 <= f[k] <= k + 1
  ensures forall k: int :: 0 <= k < n - 1 ==> f[k] <= f[k + 1]
{
  f := [];
  var cur: int := 0;
  var i: int := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |f| == i
    invariant cur == (if i == 0 then 0 else f[i - 1])
    invariant i > 0 ==> f[0] == m[0] + 1
    invariant forall k: int :: 0 < k < i ==> f[k] == max2(m[k] + 1, f[k - 1])
    invariant forall k: int :: 0 <= k < i ==> m[k] + 1 <= f[k] <= k + 1
    invariant forall k: int :: 0 <= k < i - 1 ==> f[k] <= f[k + 1]
    decreases n - i
  {
    if m[i] + 1 > cur {
      cur := m[i] + 1;
    }
    assert i > 0 ==> cur == max2(m[i] + 1, f[i - 1]);
    f := f + [cur];
    i := i + 1;
  }
}

method backward(m: seq<int>, f: seq<int>, n: int) returns (g: seq<int>, total: int)
  requires |m| == n && |f| == n && n <= 3037000499
  requires forall i: int :: 0 <= i < n ==> 0 <= m[i]
  requires forall k: int :: 0 <= k < n ==> m[k] + 1 <= f[k] <= k + 1
  ensures bwd(f, g, n)
  ensures forall k: int :: 0 <= k < n ==> f[k] <= g[k] <= k + 1
  ensures total == sum_below(m, g)
  ensures 0 <= total <= n * 3037000499
{
  g := f;
  total := 0;
  var j: int := n - 1;
  while j >= 0
    invariant -1 <= j < n
    invariant |g| == n
    invariant forall k: int :: 0 <= k <= j ==> g[k] == f[k]
    invariant j < n - 1 ==> g[n - 1] == f[n - 1]
    invariant forall k: int :: j < k < n - 1 ==> g[k] == max2(f[k], g[k + 1] - 1)
    invariant forall k: int :: j < k < n ==> f[k] <= g[k] <= k + 1
    invariant total == sum_below(m[j + 1..], g[j + 1..])
    invariant 0 <= total <= (n - 1 - j) * 3037000499
    decreases j + 1
  {
    var g0 := g;
    if j < n - 1 && g[j + 1] - 1 > g[j] {
      g := g[j := g[j + 1] - 1];
    }
    assert g[j + 1..] == g0[j + 1..];
    sum_step(m, g, j);
    total := total + ((g[j] - 1) - m[j]);
    j := j - 1;
  }
  assert m[0..] == m;
  assert g[0..] == g;
}

lemma g_valid(n: int, m: seq<int>, f: seq<int>, g: seq<int>)
  requires |m| == n
  requires bwd(f, g, n)
  requires forall k: int :: 0 <= k < n ==> 0 <= m[k]
  requires forall k: int :: 0 <= k < n ==> m[k] + 1 <= f[k] <= k + 1
  requires forall k: int :: 0 <= k < n - 1 ==> f[k] <= f[k + 1]
  requires forall k: int :: 0 <= k < n ==> f[k] <= g[k] <= k + 1
  ensures valid_solution(n, m, g)
{
  forall k: int | 0 <= k < n - 1
    ensures g[k] <= g[k + 1] && g[k + 1] <= g[k] + 1
  {
    assert g[k] == max2(f[k], g[k + 1] - 1);
    assert f[k] <= f[k + 1] <= g[k + 1];
  }
}

method solve(m: vec<i64>, n: i64) returns (result: i64)
  requires |m| == n
  requires n > 0
  requires n <= 3037000499
  requires forall i: int :: 0 <= i && i < n ==> 0 <= m[i] && m[i] < i + 1
  ensures result >= 0
  ensures exists dm: seq<int> :: valid_solution(n, m, dm) && sum_below(m, dm) == result
  ensures forall dm: seq<int> :: valid_solution(n, m, dm) ==> result <= sum_below(m, dm)
{
  var f := forward(m, n);
  var g, total := backward(m, f, n);
  g_valid(n, m, f, g);
  forall dm: seq<int> | valid_solution(n, m, dm)
    ensures total <= sum_below(m, dm)
  {
    forall k: int | 0 <= k < n
      ensures g[k] <= dm[k]
    {
      above_g(n, m, f, g, dm, k);
    }
    sum_mono(m, g, dm);
  }
  result := total;
}
