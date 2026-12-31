//== preamble
ghost predicate valid_input(a: int, b: int, c: int)
{
  ((1 <= a && a <= 10) && (1 <= b && b <= 10)) && (1 <= c && c <= 10)
}

ghost function all_expressions(a: int, b: int, c: int): seq<int>
{
  [(a * b) * c, a + b * c, a * b + c, a * (b + c), (a + b) * c, (a + b) + c]
}

ghost function max_of_exprs(exprs: seq<int>): int
  requires |exprs| == 6
{
  if ((exprs[0] >= exprs[1] && exprs[0] >= exprs[2]) && (exprs[0] >= exprs[3] && exprs[0] >= exprs[4])) && exprs[0] >= exprs[5] then exprs[0]
  else if (exprs[1] >= exprs[2] && exprs[1] >= exprs[3]) && (exprs[1] >= exprs[4] && exprs[1] >= exprs[5]) then exprs[1]
  else if (exprs[2] >= exprs[3] && exprs[2] >= exprs[4]) && exprs[2] >= exprs[5] then exprs[2]
  else if exprs[3] >= exprs[4] && exprs[3] >= exprs[5] then exprs[3]
  else if exprs[4] >= exprs[5] then exprs[4]
  else exprs[5]
}

ghost function max_expression(a: int, b: int, c: int): int
  requires valid_input(a, b, c)
{
  max_of_exprs(all_expressions(a, b, c))
}

ghost predicate is_max_of_all_expressions(result: int, a: int, b: int, c: int)
  requires valid_input(a, b, c)
{
  result in all_expressions(a, b, c)
  && (forall i: int :: 0 <= i && i < |all_expressions(a, b, c)| ==> result >= all_expressions(a, b, c)[i])
}
//== signature
method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 10
  requires 1 <= b
  requires b <= 10
  requires 1 <= c
  requires c <= 10
  ensures is_max_of_all_expressions(result, a, b, c)
  ensures result == max_expression(a, b, c)
//== solution
lemma max_of_six(s: seq<int>, r: int)
  requires |s| == 6
  requires r in s
  requires forall i: int :: 0 <= i < 6 ==> r >= s[i]
  ensures r == max_of_exprs(s)
{
}

lemma is_max(s: seq<int>, r: int, a: int, b: int, c: int)
  requires valid_input(a, b, c)
  requires s == all_expressions(a, b, c)
  requires r in s
  requires forall i: int :: 0 <= i < 6 ==> r >= s[i]
  ensures is_max_of_all_expressions(r, a, b, c)
  ensures r == max_expression(a, b, c)
{
  max_of_six(s, r);
}

method solve(a: i64, b: i64, c: i64) returns (result: i64)
  requires 1 <= a
  requires a <= 10
  requires 1 <= b
  requires b <= 10
  requires 1 <= c
  requires c <= 10
  ensures is_max_of_all_expressions(result, a, b, c)
  ensures result == max_expression(a, b, c)
{
  var e0 := (a * b) * c;
  var e1 := a + b * c;
  var e2 := a * b + c;
  var e3 := a * (b + c);
  var e4 := (a + b) * c;
  var e5 := (a + b) + c;
  ghost var s := [e0, e1, e2, e3, e4, e5];
  assert s == all_expressions(a, b, c);
  var r := e0;
  if e1 > r { r := e1; }
  if e2 > r { r := e2; }
  if e3 > r { r := e3; }
  if e4 > r { r := e4; }
  if e5 > r { r := e5; }
  assert r in s;
  assert forall i: int :: 0 <= i < 6 ==> r >= s[i];
  is_max(s, r, a, b, c);
  result := r;
}
