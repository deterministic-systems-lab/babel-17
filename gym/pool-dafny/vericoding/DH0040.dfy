//== preamble
//== signature
method decode_cyclic(s: vec<i64>) returns (res: vec<i64>)
  ensures |s| == |res|
  ensures forall i: int :: (|s| - |s| % 3 <= i && i < |s|) ==> res[i] == s[i]
  ensures forall i: int :: (0 <= i && i < |s| - |s| % 3) ==> (i % 3 == 0 ==> s[i + 2] == res[i])
  ensures forall i: int :: (0 <= i && i < |s| - |s| % 3) ==> (i % 3 == 1 ==> res[i] == s[i - 1])
  ensures forall i: int :: (0 <= i && i < |s| - |s| % 3) ==> (i % 3 == 2 ==> res[i] == s[i - 1])
//== solution
// the port's ghost-fn decoded, which only its def uses
ghost function decoded(t: seq<int>, j: int): int
  requires 0 <= j && j < |t|
{
  if j < |t| - |t| % 3 then (if j % 3 == 0 then t[j + 2] else t[j - 1]) else t[j]
}

method decode_cyclic(s: vec<i64>) returns (res: vec<i64>)
  ensures |s| == |res|
  ensures forall i: int :: (|s| - |s| % 3 <= i && i < |s|) ==> res[i] == s[i]
  ensures forall i: int :: (0 <= i && i < |s| - |s| % 3) ==> (i % 3 == 0 ==> s[i + 2] == res[i])
  ensures forall i: int :: (0 <= i && i < |s| - |s| % 3) ==> (i % 3 == 1 ==> res[i] == s[i - 1])
  ensures forall i: int :: (0 <= i && i < |s| - |s| % 3) ==> (i % 3 == 2 ==> res[i] == s[i - 1])
{
  var n := |s|;
  var m := n - n % 3;
  res := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |res| == i
    invariant forall j: int :: 0 <= j < i ==> res[j] == decoded(s, j)
    decreases n - i
  {
    if i < m {
      if i % 3 == 0 {
        res := res + [s[i + 2]];
      } else {
        res := res + [s[i - 1]];
      }
    } else {
      res := res + [s[i]];
    }
    i := i + 1;
  }
}
