// intent: Given N S-shaped pieces and M c-shaped pieces, find the maximum number of "Scc groups" that can be formed. Each Scc group requires exactly 1 S-shaped piece and 2 c-shaped pieces. Additionally, 2 c-shaped pieces can be combined to create 1 S-shaped piece.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0661 (apps apps_test_4697; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(n: int, m: int)
{
    n >= 0 && m >= 0
}

ghost function MaxSccGroups(n: int, m: int): int
  requires ValidInput(n, m)
{
    var directGroups := if n < m / 2 then n else m / 2;
    var remainingCPieces := m - directGroups * 2;
    var additionalGroups := remainingCPieces / 4;
    directGroups + additionalGroups
}
//== signature
method solve(n: int, m: int) returns (result: int)
  requires ValidInput(n, m)
  ensures result >= 0
  ensures result == MaxSccGroups(n, m)
//== solution
method solve(n: int, m: int) returns (result: int)
  requires ValidInput(n, m)
  ensures result >= 0
  ensures result == MaxSccGroups(n, m)

{
    var directGroups := if n < m / 2 then n else m / 2;
    var remainingCPieces := m - directGroups * 2;
    var additionalGroups := remainingCPieces / 4;
    result := directGroups + additionalGroups;
}
