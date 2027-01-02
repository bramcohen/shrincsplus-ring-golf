# hM1. Separate the case choice from the menu draw

Start at d567274d44 and import the 48 missing InteriorHistory and
InteriorParam modules reachable from Uniform2752InteriorParamMenu
at 79dac89eb. Keep existing int3 declarations unchanged. This
includes the corrected late markers from f403bea40. Use the
namespace InteriorFold.Joint.History and the opens of ParamMenu.

## The common base

Strengthen InteriorFrontMenu2752 and InteriorCaseMenu2752.
The whole base description agrees across these menus. This gives
one fixed schedule independent of every price witness.

```lean
def varyingSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (v : Bucket q → Ticket → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (placement k a r) (menuAt q (v a r))
  facts a r e _ := tapeFacts lo hi (completeAtLoad q) e
    (placement k a r) (menuAt q (v a r))

variable {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)

theorem baseFixed (v : Bucket q → Ticket → ℕ) (a : Bucket q) (r : Ticket) :
    ((varyingSource k q lo hi v).family.data a r).base =
      ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base
```

The menu occurs only in Recipe.length. Recipe.draw.base applies
measured to raw, and neither raw nor measured uses this length.
Thus reflexivity proves the statement, even off event. This does
not imply equality of masses. Define the actual event for a case
using only that common key.

```lean
def caseMass (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (a : Bucket q) (r : Ticket) : ℚ :=
  Masks.ind (interiorD k q a r ∧ Helpers.A k q a r ∧
    (descKey ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base).Matches
      selected k q c)

theorem caseBound (v : Bucket q → Ticket → ℕ) (c : Case) (a : Bucket q) (r : Ticket) :
    caseMass k q lo hi c a r ≤
      (varyingSource k q lo hi v).family.toPaths.sched selected c a r
```

On a miss the claim is nonnegativity. On a hit use Source.covers
for this particular v. Every summand of nonzero mass has the base
key by DrawData.key_of_mass and hence matches c by baseFixed.
Filtering removes only zero terms. This proves the bound for
every v without exchanging the choice with either average.

## Paying the simultaneous cover

On an interior draw satisfying Helpers.A apply Family.valid to
the zero menu and PathKey.unique at q positive. The matching case
has mass one, and all others have nonnegative mass. Take both
averages and distribute over the finite case sum. For each case
separately choose the menu supplied by checks, then use caseBound
and SourceCheck.bound. The result for that pair is handoff times
exactPair. This is enough to invoke joint_of_rows and exactTotal.

```lean
theorem varyingJoint {f : Kernel}
    (checks : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∀ c ∈ cases selected k q, ∃ v : Bucket q → Ticket → ℕ,
        Nonempty (SourceCheck (varyingSource k q lo hi v) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

The intermediate bound is 4271/2 and multiplication gives
2239234048 ticks. This target is exactly LowGaps.joint.
The same fixed indicator also supplies pos and dom for the
per-case route. To get Sound there one must absorb handoff
into a certified numerator. A global price alone does not prove
that comparison. For example two nonnegative rows (2,0) and
(1,1) have equal total but the first coordinates violate 2 ≤ 1.

## Remaining scope

The 75 pairs have 9704 cases. The census under 6.2.2 has 200
descendants, including 176 at stage four. This argument addresses
the simultaneous cover and transfer at 6.2.2.1.2. Producing the
physical quotes, the matrix constraints and the common numerical
price remains separate. Do not count a conditional joint as a
closed field.
