# Actual path ranks as binary token observations (6.2.2.13)

For block b use Paths.radix b target indices with multiplicity one.
At fixed target a and start r use all pairs of a helper index y and
a discrepancy word u : Fin 16, each with weight one. Use Paths.digitAt
on the global day 4*b+j. Let live r u j mean r ≤ j and no disagreement
in [r,j) (j ≤ 4). Give the observation degree 1 if live at 4, else 0.
For j below four set unresolved bit j iff

    not live r u j or
      (not u.testBit j and digitAt b y (4*b+j) < digitAt b a (4*b+j)).

In particular r=4 always survives and never resolves in the block.
Write rankToken b a r for this list of atoms. Then

    theorem rankTokens (b : Nat) (M : MaskIn) (hn : M.n = radix b) :
        Tokens M (List.finRange (radix b)) (fun _ => 1) (rankToken b)

The target weights sum to the radix and the list of pairs has length
radix b times 16, including repeated rank words and all free prefix
and suffix bits. The degree is Boolean. Apply tokenTable with these
lists to get masks = some ideal on the exact block observations for
every admissible MaskIn at this radix. This specifies the mathematical
profile function. It does not evaluate a generator or claim a runtime
for it.

For a physical helper h, if on a given date its contact is exactly
live, the discrepancy bit means direction disagreement and the two
digits have the displayed values, the output bit is equivalent to
¬Resolves for h by Boolean negation. Combining the four bits as
a + 2b + 4c + 8d (Boolean values) is exact by the sixteen cases.
The hypotheses about contacts concern a token's own active interval.
A helper can carry multiple disjoint tokens in the larger proof, so
one may instead use the contact of a restricted interval and the
same argument with the contact predicate restricted to that interval.
