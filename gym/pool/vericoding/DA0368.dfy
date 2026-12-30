// intent: Given an N×M grid of cards (all initially face up), perform one operation for each card position (i,j): flip the card at position (i,j) and all cards in the 8 adjacent positions (sharing a side or corner), if those positions exist in the grid. Determine how many cards face down after all N×M operations are completed.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0368 (apps apps_test_1922; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(N: int, M: int)
{
    N >= 1 && M >= 1
}

ghost function CountFaceDownCards(N: int, M: int): int
    requires ValidInput(N, M)
{
    if N == 1 && M == 1 then 1
    else if N == 1 then M - 2
    else if M == 1 then N - 2
    else (N - 2) * (M - 2)
}
//== signature
method solve(N: int, M: int) returns (result: int)
    requires ValidInput(N, M)
    ensures result == CountFaceDownCards(N, M)
    ensures result >= 0
//== solution
lemma CountFaceDownCardsNonNegative(N: int, M: int)
    requires ValidInput(N, M)
    ensures CountFaceDownCards(N, M) >= 0
{
    if N == 1 && M == 1 {
        assert CountFaceDownCards(N, M) == 1;
    } else if N == 1 {
        assert M >= 1;
        if M == 1 {
            assert false; // This case is covered by N == 1 && M == 1
        } else if M == 2 {
            assert CountFaceDownCards(N, M) == M - 2 == 0;
        } else {
            assert M >= 3;
            assert CountFaceDownCards(N, M) == M - 2 >= 1;
        }
    } else if M == 1 {
        assert N >= 2;
        if N == 2 {
            assert CountFaceDownCards(N, M) == N - 2 == 0;
        } else {
            assert N >= 3;
            assert CountFaceDownCards(N, M) == N - 2 >= 1;
        }
    } else {
        assert N >= 2 && M >= 2;
        if N == 2 || M == 2 {
            assert (N - 2) * (M - 2) == 0;
        } else {
            assert N >= 3 && M >= 3;
            assert (N - 2) >= 1 && (M - 2) >= 1;
            assert (N - 2) * (M - 2) >= 1;
        }
        assert CountFaceDownCards(N, M) == (N - 2) * (M - 2) >= 0;
    }
}

method solve(N: int, M: int) returns (result: int)
    requires ValidInput(N, M)
    ensures result == CountFaceDownCards(N, M)
    ensures result >= 0

{
    if N == 1 && M == 1 {
        result := 1;
    } else if N == 1 {
        result := M - 2;
    } else if M == 1 {
        result := N - 2;
    } else {
        result := (N - 2) * (M - 2);
    }
    
    CountFaceDownCardsNonNegative(N, M);
}
