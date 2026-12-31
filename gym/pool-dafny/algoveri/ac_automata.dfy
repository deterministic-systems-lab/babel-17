//== preamble
ghost predicate matches_at(haystack: seq<int>, needle: seq<int>, start_index: int)
{
  (0 <= start_index && start_index + |needle| <= |haystack|)
  && (forall i: int :: 0 <= i < |needle| ==> haystack[start_index + i] == needle[i])
}
//== signature
method ac_automata_search(haystack: vec<i64>, patterns: vec<vec<i64>>) returns (results: vec<(i64, i64)>)
  requires |patterns| > 0
  requires |haystack| < 1000000
  requires |patterns| < 1000000
  requires forall i: int :: 0 <= i < |patterns| ==> |patterns[i]| < 1000000
  ensures forall i: int :: 0 <= i < |results| ==>
    ((results[i].0 >= 0 && results[i].1 >= 0) && (0 <= results[i].0 && results[i].0 < |patterns|))
    && matches_at(haystack, patterns[results[i].0], results[i].1)
  ensures forall pid: int, start: int ::
    ((0 <= pid && pid < |patterns|) && (0 <= start && start <= |haystack| - |patterns[pid]|))
    && matches_at(haystack, patterns[pid], start)
    ==> exists k: int :: (0 <= k && k < |results|) && (pid, start) == results[k]
//== solution
method ac_automata_search(haystack: vec<i64>, patterns: vec<vec<i64>>) returns (results: vec<(i64, i64)>)
  requires |patterns| > 0
  requires |haystack| < 1000000
  requires |patterns| < 1000000
  requires forall i: int :: 0 <= i < |patterns| ==> |patterns[i]| < 1000000
  ensures forall i: int :: 0 <= i < |results| ==>
    ((results[i].0 >= 0 && results[i].1 >= 0) && (0 <= results[i].0 && results[i].0 < |patterns|))
    && matches_at(haystack, patterns[results[i].0], results[i].1)
  ensures forall pid: int, start: int ::
    ((0 <= pid && pid < |patterns|) && (0 <= start && start <= |haystack| - |patterns[pid]|))
    && matches_at(haystack, patterns[pid], start)
    ==> exists k: int :: (0 <= k && k < |results|) && (pid, start) == results[k]
{
  var n := |haystack|;
  var np := |patterns|;
  var res: seq<(i64, i64)> := [];
  var pid := 0;
  while pid < np
    invariant 0 <= pid <= np
    invariant |res| <= pid * 1000001
    invariant forall r: int :: 0 <= r < |res| ==>
      0 <= res[r].0 < |patterns| && res[r].1 >= 0 && matches_at(haystack, patterns[res[r].0], res[r].1)
    invariant forall q: int, s: int ::
      (0 <= q < pid && 0 <= s <= n - |patterns[q]| && matches_at(haystack, patterns[q], s)
       ==> exists k: int :: 0 <= k < |res| && (q, s) == res[k])
  {
    var m := |patterns[pid]|;
    var i := 0;
    ghost var w: seq<int> := [];
    while i <= n - m
      invariant 0 <= i && (i == 0 || i <= n - m + 1)
      invariant |res| <= pid * 1000001 + i
      invariant forall r: int :: 0 <= r < |res| ==>
        0 <= res[r].0 < |patterns| && res[r].1 >= 0 && matches_at(haystack, patterns[res[r].0], res[r].1)
      invariant forall q: int, s: int ::
        (0 <= q < pid && 0 <= s <= n - |patterns[q]| && matches_at(haystack, patterns[q], s)
         ==> exists k: int :: 0 <= k < |res| && (q, s) == res[k])
      invariant |w| == i
      invariant forall s: int :: 0 <= s < i && matches_at(haystack, patterns[pid], s) ==> 0 <= w[s] < |res| && res[w[s]] == (pid, s)
    {
      var j := 0;
      while j < m && haystack[i + j] == patterns[pid][j]
        invariant 0 <= j <= m
        invariant forall t: int :: 0 <= t < j ==> haystack[i + t] == patterns[pid][t]
      {
        j := j + 1;
      }
      if j == m {
        assert matches_at(haystack, patterns[pid], i);
        ghost var before := res;
        w := w + [|res|];
        res := res + [(pid, i)];
        forall q: int, s: int | 0 <= q < pid && 0 <= s <= n - |patterns[q]| && matches_at(haystack, patterns[q], s)
          ensures exists k: int :: 0 <= k < |res| && (q, s) == res[k]
        {
          var k :| 0 <= k < |before| && (q, s) == before[k];
          assert res[k] == before[k];
        }
      } else {
        assert !matches_at(haystack, patterns[pid], i);
        w := w + [0];
      }
      i := i + 1;
    }
    forall q: int, s: int | 0 <= q < pid + 1 && 0 <= s <= n - |patterns[q]| && matches_at(haystack, patterns[q], s)
      ensures exists k: int :: 0 <= k < |res| && (q, s) == res[k]
    {
      if q == pid {
        assert res[w[s]] == (q, s);
      }
    }
    pid := pid + 1;
  }
  results := res;
}
