//== preamble
ghost function list_product(nums: seq<int>): int
  decreases |nums|
{
  if |nums| == 0 then 1 else nums[0] * list_product(nums[1..])
}
//== signature
method product_except_self(nums: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: 0 <= i < |nums| ==> in_i64(list_product(nums[..i]))
  requires forall i: int {:trigger list_product(nums[i + 1..])} :: 0 <= i < |nums| ==> in_i64(list_product(nums[i + 1..]))
  requires forall i: int :: 0 <= i < |nums| ==> in_i64(list_product(nums[..i]) * list_product(nums[i + 1..]))
  ensures |result| == |nums|
  ensures forall i: int :: 0 <= i < |nums| ==> result[i] == list_product(nums[..i]) * list_product(nums[i + 1..])
//== solution
lemma prod_drop(s: seq<int>, k: int)
  requires 0 <= k < |s|
  ensures list_product(s[k..]) == s[k] * list_product(s[k + 1..])
{
  assert s[k..][0] == s[k];
  assert s[k..][1..] == s[k + 1..];
}

lemma mul_assoc(a: int, b: int, c: int)
  ensures a * (b * c) == (a * b) * c
{
}

lemma prod_snoc(a: seq<int>, x: int)
  ensures list_product(a + [x]) == list_product(a) * x
  decreases |a|
{
  if |a| > 0 {
    prod_snoc(a[1..], x);
    assert (a + [x])[0] == a[0];
    assert (a + [x])[1..] == a[1..] + [x];
    assert list_product(a + [x]) == a[0] * (list_product(a[1..]) * x);
    mul_assoc(a[0], list_product(a[1..]), x);
  } else {
    assert a + [x] == [x];
  }
}

lemma prod_take(s: seq<int>, i: int)
  requires 0 <= i < |s|
  ensures list_product(s[..i + 1]) == list_product(s[..i]) * s[i]
{
  assert s[..i + 1] == s[..i] + [s[i]];
  prod_snoc(s[..i], s[i]);
}

method product_except_self(nums: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: 0 <= i < |nums| ==> in_i64(list_product(nums[..i]))
  requires forall i: int {:trigger list_product(nums[i + 1..])} :: 0 <= i < |nums| ==> in_i64(list_product(nums[i + 1..]))
  requires forall i: int :: 0 <= i < |nums| ==> in_i64(list_product(nums[..i]) * list_product(nums[i + 1..]))
  ensures |result| == |nums|
  ensures forall i: int :: 0 <= i < |nums| ==> result[i] == list_product(nums[..i]) * list_product(nums[i + 1..])
{
  var n := |nums|;
  var r: seq<i64> := [];
  var pre: int := 1;
  var i := 0;
  assert nums[..0] == [];
  while i < n
    invariant 0 <= i <= n
    invariant |r| == i
    invariant pre == list_product(nums[..i])
    invariant forall j: int :: 0 <= j < i ==> r[j] == list_product(nums[..j])
    decreases n - i
  {
    assert in_i64(list_product(nums[..i]));
    r := r + [pre];
    prod_take(nums, i);
    pre := pre * nums[i];
    i := i + 1;
  }
  var suf: int := 1;
  var k := n;
  assert nums[n..] == [];
  while k > 0
    invariant 0 <= k <= n
    invariant |r| == n
    invariant suf == list_product(nums[k..])
    invariant forall j: int :: 0 <= j < k ==> r[j] == list_product(nums[..j])
    invariant forall j: int :: k <= j < n ==> r[j] == list_product(nums[..j]) * list_product(nums[j + 1..])
    decreases k
  {
    k := k - 1;
    assert in_i64(list_product(nums[..k]) * list_product(nums[k + 1..]));
    r := r[k := r[k] * suf];
    prod_drop(nums, k);
    suf := nums[k] * suf;
  }
  result := r;
}
