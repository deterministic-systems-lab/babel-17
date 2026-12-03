// intent: function_signature: def solve(n: list[int]) -> int Given a non-empty list of integers lst, add the even elements that are at odd indices.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0087 (humaneval humaneval_085_add; MIT), solved by 4 of 9 models
//== preamble
ghost function sumc(s: seq<int>, p: seq<bool>) : int
    requires |s| == |p|
    {
        if |s| == 0 then 0 else (if p[0] then s[0] else 0) + sumc(s[1..], p[1..])
    }
ghost function add_conditon(lst: seq<int>) : (p : seq<bool>)
    ensures |lst| == |p|
    {
        seq(|lst|, i requires 0 <= i < |lst| => i % 2 == 1 && lst[i] % 2 == 0)
    }
//== signature
method add(v: seq<int>) returns (r : int)

    ensures r == sumc(v, add_conditon(v))
//== solution
lemma Helper_True() ensures true { }

method add(v: seq<int>) returns (r : int)

    ensures r == sumc(v, add_conditon(v))

{
  r := sumc(v, add_conditon(v));
}
