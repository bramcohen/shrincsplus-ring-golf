# Composing the retained suppliers

Start with the three pinned files in [LawRebuild](LawRebuild2752.md)
and [DonorScale](DonorScale2752.md), plus Dated and Alias29Alphabet.
Replace producers only. Materialize proposed words with eval% and leave
the proof consumers in place. Use the generic decoders from f3afd0a2a.

For each LawBox the old tree cuts at every integer from 1 through
C M − 1 in order. A comparison below cut k selects exactly the left
subtree whenever the query clamped to C M − 1 is below k. Induction
on the tree therefore returns the leaf of this clamped index. Use a
list of the generated leaves with that clamp. This retains the behavior
of out-of-range reads, including the last leaf.

```lean
theorem clamp_cut (i k last : Nat) (h : k ≤ last) :
    min i last < k ↔ i < k
```

The forward implication excludes the branch in which the minimum is
last. The reverse implication uses min i last ≤ i.

For rates keep the nine dispatchers and original front references.
Read the packed triple using [RetainedFeeWord](RetainedFeeWord2752.md)
at the same endpoints, dates and flags as the old leaves. The dated
words are independent of rates. The donor producer can now use those
rates for the two singleton fees. Materialize its nine lists of 72
words with original date-major, flag-minor order. The dispatcher still
returns zero for out-of-range dates or unknown endpoints. This differs
intentionally from the rates fallback. No donor read is used to compute
a fee. For the rank supplier, materialize the pair of profile and
index words from [RankFlag](RankFlag2752.md) once per mask and book.
The polynomial checker and arithmetic producer both use this algorithm,
but their agreement is established by the original checks.

The replacement graph has to recheck all original theorems and all
downstream clients. The numerical replays justify proposing the words,
and the proof checks remain authoritative. A source-only comparison
cannot establish kernel feasibility, runtime or peak memory.

## Source replay

Run scripts/RetainedSupply2752.py with the src directory at 1b6c24256
and optionally a fresh output directory. Also use Uniform2752DonorScale,
Uniform2752RetainedFeeWord, Uniform2752LawRebuild and Uniform2752RankFlag
at f3afd0a2a (9,394 raw B). The upstream files are absent from the
current main source graph. Never mix the two donor fallback conventions.

| Supplier | Raw B | decide +kernel occurrences | SHA-256 |
|---|---:|---:|---|
| Arithmetic | 510180 | 1224 | 095722dc38ae07cfb9114313467583d4d1cc344b69a9313225c5dd23ad3fd182 |
| Donor | 71356 | 0 | 61dd8f96d5797b93437aac9f61e6fef3579c1c554ccb7ff40c8fbfadbb41dda4 |
| RankPacking | 254415 | 1035 | e42ac0cc4613418431431da31b35f02cac51d573a61eaefdb872c3078fdc04f8 |

The total with helpers is **845,345 raw B**. All three source tails
from upper1_0_0, donorRow and r0 respectively are byte-identical.
Against the stage allowance of 1,294,379 B this gives 449,034 B of
source headroom. With Product still conditional at 2,075,150 B the
combined scenario leaves 85,724 B. This replaces the wrapper estimate
in RetainedFeeWord. No build of these generated files is claimed.
