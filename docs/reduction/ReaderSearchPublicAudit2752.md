# R.5.4.3.3.7 and R.14.1 — which witness moves?

Paper review for #556. Source observations measured by inspection of
Carbon3GoodAtNormalizedR54 and its falsifier at c9405c9dc3,
NonceAwayEligibility2752 at 2f97c29e66, NoncePublicClosure2752 at
ff947baf6f and NonceOverlayCarry2752 with its Lean dependencies at
7eb999adb9. Numerical witness values below are exact calculations from
the source, without sampling. No build or performance claims.

## W3 verdict

Astra is right. Carbon §§3 and 5.3 diagnose a genuine obstruction to
reusing a *fixed* Paid. They overstate its implication for higher, which
quantifies over Paid. Carbon §7.1 already supersedes that conclusion.
Keep the current Direct conjunct. SearchPublic suffices as an intermediate
comparison on the direct part, alongside upper agreement.

In the G4 model of tools/falsify_r54_goodat_upgrade.py take raw 5 and
backgrounds y = (1,2,0,1,2,0,0), z = (1,2,0,2,2,0,0).
ModelPaidRun(1,5,y,False) loses direct agreement at z. But
ModelPaidRun(1,5,z,False) agrees there, with the same leaves
(5·31+1) mod 97 = 59 and carry (59·13+2·7+0·3+1) mod 64 = 14.
The enumerator omits precisely the combination of place 1 and owner-zero
byte different from 1 even with the dependency flag false. More generally
use the background's first five entries padded with zeros and disable the
dependency. The restricted witness pool cannot refute the unrestricted
existence claim. This example diagnoses the test. The actual existence
argument follows separately.

## Changing the witness at a fixed place

Use RelatedUpper raw p₀ h g. On the original mixed list the answers agree,
so UpperWalk.onList identifies the lists and permits reversal. Direct
agreement is needed only away from p₀. For eligible x use the background
b q = if Direct q then g q else x.h q. On the common reads a direct
query has no owner row, hence is away from every place. There b agrees
with x.h by the relation and eligibility. This includes the root by
root_common. Classified chains are outside Direct.

As in PublicEligible.move, use firstPaid with x.m, x.a and the selected
top bank (selectPhys_some x.selected).1. This keeps x.p, resetting the
trial index to zero. The firstHash override is confined to the first
tag-3 read. It leaves common reads, coefficient reads (byte 1), chains
and Direct (bytes 0 or 4) intact. Thus the new hash answers all Direct
queries as g requires, including those at p₀. For publicRing use the
three searches and carry with the original upper schedule first, then
transport the schedule by RelatedUpper.scheduled. There is no earlier
trial obligation at zero. This is the witness change in EligiblePaid.moveAway.

Reverse the relation for the other implication. Existence at each place
therefore agrees. In the inhabited case transport a chosen witness and
compare with the other choice by EligiblePaid.carry at that place. In
the empty case both defaults are zero (publicCarry_iff). This does not
transfer a prescribed run or its entire history.

## Overlay repair for the carry part of #569

Accept 7eb999adb9. Carbon §5.2 Cor. 5.4 and the parenthetical in §7.2
cannot infer Keeps for an ordinary overlay. A genuine salt cell in D
is off freeP. Ordinary word zero remains zero while installed salt one
requires one. This is a counterexample to the inference from overlay
alone, without asserting a live shifted pair.

Write h for the old ordinary hash, g for the shifted ordinary hash,
G for the old gate. Use the auxiliary completion

    H q = if q ∈ freeP G.fams G.Δ G.sk then g q else G.T q.

Keeps G D H follows pointwise. Apply attached for the compiled direct
rows, TopReplay.scheduled with the undo packet, and DirectGate.read
with Fixed from NonceDirectCache. For a scheduled chain query use
UpperWalk.bank, for Direct use Bank.included, then hb in both cases.
On free cells g = H = h at these reads. On other cells membership in D
gives g = h by ordinary overlay itself. No equality H = g on genuine
salt cells is used.

Here the stronger fixed-x result holds. mixedOnList and UpperWalk.onList
give the same mixed answers and list, hence the same first-tree evaluation
by evalList. For any candidate hash the scheduled equations have the same
indices and right sides. The direct equations agree everywhere on Direct.
Launch, RingCut and CoeffAt stay unchanged at fixed raw and x. Transport
the existential and compare carries as above. No receipt premise is needed.

Keep H for physical reads. Moving a physical conclusion back to g needs
a separate agreement argument for the reads in question. In particular
this repair supplies neither the one/two equalities assumed in §7.2
(see #569) nor agreement of installed salts between two rows for §7.5.
The latter needs an explicit row constraint or a derivation from the
chosen transport. Full mask and fixed-table stability remain open here.
