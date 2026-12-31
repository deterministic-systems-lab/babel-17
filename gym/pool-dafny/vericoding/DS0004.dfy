//== preamble
//== signature
method argsort(a: vec<i64>) returns (result: vec<i64>)
  ensures |result| == |a|
  ensures forall i: int, j: int :: ((((0 <= i && i < j) && j < |result|) && (0 <= result[i] && result[i] < |a|)) && (0 <= result[j] && result[j] < |a|)) ==> a[result[i]] <= a[result[j]]
  ensures forall i: int :: 0 <= i && i < |result| ==> 0 <= result[i] && result[i] < |a|
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result|) ==> result[i] != result[j]
//== solution
method argsort(a: vec<i64>) returns (result: vec<i64>)
  ensures |result| == |a|
  ensures forall i: int, j: int :: ((((0 <= i && i < j) && j < |result|) && (0 <= result[i] && result[i] < |a|)) && (0 <= result[j] && result[j] < |a|)) ==> a[result[i]] <= a[result[j]]
  ensures forall i: int :: 0 <= i && i < |result| ==> 0 <= result[i] && result[i] < |a|
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result|) ==> result[i] != result[j]
{
  var n := |a|;
  var r: seq<i64> := [];
  while |r| < n
    invariant |r| <= n
    invariant forall p: int :: 0 <= p < |r| ==> r[p] == p
  {
    r := r + [|r|];
  }
  var k := 0;
  while k < n
    invariant 0 <= k <= n
    invariant |r| == n
    invariant forall p: int :: 0 <= p < n ==> 0 <= r[p] < n
    invariant forall p: int, q: int :: 0 <= p < q < n ==> r[p] != r[q]
    invariant forall p: int, q: int :: 0 <= p < q < k ==> a[r[p]] <= a[r[q]]
    invariant forall p: int, q: int :: 0 <= p < k && k <= q < n ==> a[r[p]] <= a[r[q]]
    decreases n - k
  {
    var m := k;
    var j := k + 1;
    while j < n
      invariant k <= m < n
      invariant k < j <= n
      invariant forall t: int :: k <= t < j ==> a[r[m]] <= a[r[t]]
      decreases n - j
    {
      if a[r[j]] < a[r[m]] {
        m := j;
      }
      j := j + 1;
    }
    r := r[k := r[m]][m := r[k]];
    k := k + 1;
  }
  result := r;
}
