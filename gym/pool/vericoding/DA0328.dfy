// intent: Given n games with costs and m bills with values, determine how many games can be bought by processing games in order. For each game, use the first available bill if it has sufficient value to buy the game, otherwise skip the game. Return total games bought.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0328 (apps apps_test_1661; MIT), solved by 7 of 9 models
//== preamble
ghost function countBuyableGames(games: seq<int>, bills: seq<int>): int
    requires forall i :: 0 <= i < |games| ==> games[i] >= 1
    requires forall i :: 0 <= i < |bills| ==> bills[i] >= 1
{
    if |games| == 0 then 0
    else if |bills| == 0 then 0
    else if bills[0] >= games[0] then 1 + countBuyableGames(games[1..], bills[1..])
    else countBuyableGames(games[1..], bills)
}

ghost predicate ValidInput(n: int, m: int, games: seq<int>, bills: seq<int>)
{
    n >= 1 && m >= 1 &&
    |games| == n && |bills| == m &&
    (forall i :: 0 <= i < |games| ==> 1 <= games[i] <= 1000) &&
    (forall i :: 0 <= i < |bills| ==> 1 <= bills[i] <= 1000)
}
//== signature
method solve(n: int, m: int, games: seq<int>, bills: seq<int>) returns (result: int)
    requires ValidInput(n, m, games, bills)
    ensures 0 <= result <= n
    ensures result <= m
    ensures result == countBuyableGames(games, bills)
//== solution
lemma CountBuyableGamesProperties(games: seq<int>, bills: seq<int>)
    requires forall i :: 0 <= i < |games| ==> games[i] >= 1
    requires forall i :: 0 <= i < |bills| ==> bills[i] >= 1
    ensures 0 <= countBuyableGames(games, bills) <= |games|
    ensures countBuyableGames(games, bills) <= |bills|
{
    if |games| == 0 {
    } else if |bills| == 0 {
    } else if bills[0] >= games[0] {
        CountBuyableGamesProperties(games[1..], bills[1..]);
    } else {
        CountBuyableGamesProperties(games[1..], bills);
    }
}

method solve(n: int, m: int, games: seq<int>, bills: seq<int>) returns (result: int)
    requires ValidInput(n, m, games, bills)
    ensures 0 <= result <= n
    ensures result <= m
    ensures result == countBuyableGames(games, bills)

{
    CountBuyableGamesProperties(games, bills);
    
    var g := games;
    var b := bills;
    result := 0;
    
    while |g| > 0 && |b| > 0
        invariant 0 <= |g| <= |games|
        invariant 0 <= |b| <= |bills|
        invariant forall i :: 0 <= i < |g| ==> g[i] >= 1
        invariant forall i :: 0 <= i < |b| ==> b[i] >= 1
        invariant result + countBuyableGames(g, b) == countBuyableGames(games, bills)
        invariant 0 <= result <= |games| - |g|
    {
        if b[0] >= g[0] {
            result := result + 1;
            g := g[1..];
            b := b[1..];
        } else {
            g := g[1..];
        }
    }
}
