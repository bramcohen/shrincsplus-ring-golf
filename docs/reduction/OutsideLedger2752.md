# An independent outside ledger

In Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754 with the opens
of Uniform2754FinalRows21, import just Uniform2754FinalLoads21 and
Uniform2754OrdinaryHistoryOther in Uniform2754FinalOutside21. Move

```lean
def outsideFour := (univ : Finset (Fin 44)).filter (fun j => j.val < 28 ∨ 31 < j.val)
def outsideDelta (j : Fin 44) : ℚ :=
  tableCost (remaining j) * 10^6 - remainderUnits j.val / 100
theorem outsideReference :
    (∑ j ∈ outsideFour, remainderUnits j.val / 100) = 223761/100
theorem outsideSigned :
    tableCost otherLayers * 10^6 = 223761/100 + ∑ j ∈ outsideFour, outsideDelta j
```

Every missing index has value 28, 29, 30 or 31. The reference function
vanishes on each by definition. Extend the sum to all indices by
sum_subset, then apply unitSum and divide by 100. The same extension
for the actual costs uses coveredZero on these four indices. Apply
remainingSum, multiply by a million and distribute the subtraction
inside the signed sum. Cancelling the reference yields outsideSigned
with no sign requirement on the differences. These are the existing
proofs. Include the axiom query on outsideReference as well.

Import this file from FinalRows21, retaining FinalDirect21 there.
Leave outside_size, outside_bound and fundedRows21 in FinalRows21
and pooledSigned in FinalBalance21. This preserves both original APIs.
Import the new file in place of FinalBalance21 in ChainRimLedger and
OutsideTripleBalance. The former still gets retained_exact directly
from FinalLoads21. The latter uses outsideSigned twice. Neither proof
needs the construction of a funded dispatch.

## Scope

Run `python3 -I -B docs/reduction/scripts/OutsideLedger2752.py DIR REPORT`
on the FrameLeaves inputs. Five lines have SHA256
`652863c43e5a6be55b956196bab21af7f99678b0ed90e97db4ee3fef20c5ba8e`.
For 200 fixed roots the first edit alone removes nothing. Together
they disconnect 163 modules including the old two wrappers, 157928
count and 127728 reduction bytes before replacement costs. Charge
the new leaf and both clients. Deduct any overlap with other cuts
and any independent re-entry before using a net figure. No change
to the monetary bound or execution time is claimed.
