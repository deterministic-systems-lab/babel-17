// intent: Given n browser tabs indexed 1 to n with cursor at position pos, find minimum time to close all tabs except those in range [l, r]. Operations: move cursor (1 sec), close all tabs to left of cursor (1 sec), close all tabs to right of cursor (1 sec).
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0001 (apps apps_test_5; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(n: int, pos: int, l: int, r: int)
{
    1 <= n <= 100 && 1 <= pos <= n && 1 <= l <= r <= n
}

ghost predicate NoTabsToClose(l: int, r: int, n: int)
{
    l == 1 && r == n
}

ghost predicate OnlyCloseRight(l: int, r: int, n: int)
{
    l == 1 && r < n
}

ghost predicate OnlyCloseLeft(l: int, r: int, n: int)
{
    l > 1 && r == n
}

ghost predicate CloseBothSides(l: int, r: int, n: int)
{
    l > 1 && r < n
}
//== signature
method solve(n: int, pos: int, l: int, r: int) returns (result: int)
    requires ValidInput(n, pos, l, r)
    ensures result >= 0
    ensures NoTabsToClose(l, r, n) ==> result == 0
    ensures OnlyCloseRight(l, r, n) ==> result == abs(pos - r) + 1
    ensures OnlyCloseLeft(l, r, n) ==> result == abs(pos - l) + 1
    ensures CloseBothSides(l, r, n) && l <= pos <= r && pos - l < r - pos ==> result == (pos - l) + 1 + (r - l) + 1
    ensures CloseBothSides(l, r, n) && l <= pos <= r && pos - l >= r - pos ==> result == (r - pos) + 1 + (r - l) + 1
    ensures CloseBothSides(l, r, n) && pos > r ==> result == (pos - r) + 1 + (r - l) + 1
    ensures CloseBothSides(l, r, n) && pos < l ==> result == (l - pos) + 1 + (r - l) + 1
    ensures result <= 2 * n
//== solution
function abs(x: int): int
{
    if x >= 0 then x else -x
}

method solve(n: int, pos: int, l: int, r: int) returns (result: int)
    requires ValidInput(n, pos, l, r)
    ensures result >= 0
    ensures NoTabsToClose(l, r, n) ==> result == 0
    ensures OnlyCloseRight(l, r, n) ==> result == abs(pos - r) + 1
    ensures OnlyCloseLeft(l, r, n) ==> result == abs(pos - l) + 1
    ensures CloseBothSides(l, r, n) && l <= pos <= r && pos - l < r - pos ==> result == (pos - l) + 1 + (r - l) + 1
    ensures CloseBothSides(l, r, n) && l <= pos <= r && pos - l >= r - pos ==> result == (r - pos) + 1 + (r - l) + 1
    ensures CloseBothSides(l, r, n) && pos > r ==> result == (pos - r) + 1 + (r - l) + 1
    ensures CloseBothSides(l, r, n) && pos < l ==> result == (l - pos) + 1 + (r - l) + 1
    ensures result <= 2 * n

{
    if l == 1 && r == n {
        result := 0;
    } else if l == 1 && r < n {
        result := abs(pos - r) + 1;
    } else if l > 1 && r == n {
        result := abs(pos - l) + 1;
    } else {
        // l > 1 && r < n (CloseBothSides)
        if pos < l {
            result := (l - pos) + 1 + (r - l) + 1;
        } else if pos > r {
            result := (pos - r) + 1 + (r - l) + 1;
        } else {
            // l <= pos <= r
            if pos - l < r - pos {
                result := (pos - l) + 1 + (r - l) + 1;
            } else {
                result := (r - pos) + 1 + (r - l) + 1;
            }
        }
    }
}
