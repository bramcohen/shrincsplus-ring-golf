import Uniform2752InteriorParamCheck
import Uniform2752InteriorSortedStrings
import Uniform2752InteriorZeroSlice
import Uniform2752InteriorSweepGeometry

/-! # Unified `Quoted` & `TokenSlice.ofRecords` assembly (`6.2.2.5`, `6.2.2.5.4`, `6.2.2.5.4.1`)

Wires together:
* `Uniform2752InteriorSortedStrings` (`6.2.2.5.3.2`: sorted-date `StringLaw`s),
* `Uniform2752InteriorZeroSlice` (`6.2.2.5.4.1`: empty-fiber `TokenSlice.of_zero`),
* `Uniform2752InteriorSweepGeometry` (`6.2.2.5.4.1.6`: `sweepGeometryOfSites` / `SeededSiteData`),
* `Uniform2752InteriorParamDraw` (`pricedSlice` / `TapePrice.intervals`),
* `Uniform2752InteriorParamCheck` (`Quoted`, `sourceSlices`, `SourceCheck.bound`).

Any nonempty `(z, initial, o)` fiber supplies a `FiberSliceSpec`; empty fibers are discharged
automatically with zero extra hypotheses.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim InteriorFoldRecur
open Contacts.RootElim.Model.Histories
open _root_.Alias29.Digest (Ticket)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section QuotedAssembly
variable {k : Fin 3} {q : ℕ} {S : Source k q} {c : Case}
    {u : Program.Trace State 11} {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {B : Fin 11 → Type} [∀ i, Fintype (B i)]

/-- Witness for a single nonempty `splitDraw` fiber `f`, packaging `Histories`, `TapePrice`,
`Model.Hyp`, `sweepGeometryOfSites`, `hit`, `budget`, and the final `cost ≤ bound` inequality. -/
structure FiberSliceSpec (k : Fin 3) (f : Draw q) (bound : ℚ) : Type 1 where
  ι : Type
  ρ : Type
  Ω : Type
  Λ : Type
  [finι : Fintype ι]
  [finρ : Fintype ρ]
  [ordρ : LinearOrder ρ]
  [finΛ : Fintype Λ]
  M : Model ι ρ
  I : Finset ρ
  H : ρ → ℚ
  P : ι → ℚ
  b : ι → ℚ
  D : M.Histories I Ω Λ
  fallback : Λ
  p : Ω → ι → ℚ
  gDraw : Ω → Draw q
  common : ℚ
  nn : 0 ≤ common
  cover : ∀ a r, f a r ≤ ∑ x ∈ D.W, gDraw x a r
  tapes : ∀ x ∈ D.W, TapePrice k (gDraw x) (common *
    ((∏ t ∈ I, M.κ t ((D.plan x).terms t)) * ∏ y ∈ (D.plan x).present, p x y))
  hyp : M.Hyp H P
  b0 : ∀ y, 0 ≤ b y
  nTag : ℕ
  jSlot : BandSites.Slot
  role : ι → BandOrder.Role
  tag : ι → Fin nTag
  tagInj : Function.Injective tag
  den : M.B = 2048
  link : ∀ cf, M.ok I cf → ∀ a : D.Ext cf, ∀ y ∈ (D.src a.val.1).heads,
    let x := (D.src a.val.1).tail y
    let r := BandOrder.sweepRank jSlot role tag
    x ∈ M.U I cf ∧ r x < r y ∧ D.labs cf a x = D.labs cf a y ∧
      ∀ t ∈ M.U I cf, r x < r t → r t < r y → D.labs cf a t ≠ D.labs cf a y
  sites : ∀ cf, M.ok I cf → ∀ y ∈ M.U I cf, (∀ t ∈ I, (cf t).2 y = none) →
    ∀ lab, (∃ a : D.Ext cf, Labels.Replay.agrees (M.U I cf)
        (BandOrder.sweepRank jSlot role tag) y lab (D.labs cf a)) →
      Nonempty (D.SweepSiteSpec b cf (BandOrder.sweepRank jSlot role tag) y lab)
  hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
    0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y
  priceLe : common * M.total I b ≤ bound

attribute [instance] FiberSliceSpec.finι FiberSliceSpec.finρ FiberSliceSpec.ordρ FiberSliceSpec.finΛ

theorem FiberSliceSpec.toTokenSlice {f : Draw q} {bound : ℚ}
    (sp : FiberSliceSpec k f bound) :
    ∃ cost, TokenSlice k f cost ∧ cost ≤ bound := by
  refine ⟨sp.common * sp.M.total sp.I sp.b, ?_, sp.priceLe⟩
  exact pricedSlice sp.D sp.fallback sp.p f sp.gDraw sp.common sp.nn sp.cover sp.tapes
    sp.hyp sp.b0
    (sp.D.sweepGeometryOfSites sp.jSlot sp.role sp.tag sp.tagInj sp.den sp.link sp.sites)
    sp.hit

/-- Complete `6.2.2.5` specification on a supported trace `u`: supplies `law`, `fit`, `code`,
and `FiberSliceSpec` ONLY on nonempty `(z, initial, o)` fibers (empty fibers are automatic). -/
structure QuotedSpec (S : Source k q) (c : Case) (u : Program.Trace State 11)
    (g : ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (B : Fin 11 → Type) [∀ i, Fintype (B i)] : Type 1 where
  posGuard : 0 ≤ g (finalState u).2.1.val
  law : ∀ i, StringLaw (B i)
  fit : ∀ i, (law i).price ≤ rowWeight u (program (16 * 2 ^ k.val) q (guardRate g) w) i
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  fiber : ∀ (z : ∀ i, B i) (initial : Finset (Fin q)),
    initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)) →
    ∀ (o : Offsets),
      (∃ (t : Desc k q) (a : Bucket q) (r : Ticket),
        t ∈ members S.family c u ∧ code t a r = z ∧
        pairOf (offsets k) t a r = (initial, o) ∧ S.family.mass t a r ≠ 0) →
      Nonempty (FiberSliceSpec k
        (splitDraw S.family c u code (pairOf (offsets k)) z (initial, o))
        (((16 * 2 ^ k.val - 1 : ℕ) : ℚ) ^ (q - u.1.2.2.1.val) *
          guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
            ∏ i, (law i).weight (z i)))

private theorem guardCost_nonneg {gr : ℚ} (hgr : 0 ≤ gr) (c0 : ℕ) (o : Offsets) :
    0 ≤ guardCost gr c0 o := by
  unfold guardCost
  have h1 : 0 ≤ (orderedCount c0 o.2 : ℚ) := Nat.cast_nonneg _
  have h2 : 0 ≤ gr ^ o.1.val := pow_nonneg hgr _
  positivity

/-- Assemble `Quoted S c u g w B` from `QuotedSpec`, discharging empty fibers via
`TokenSlice.of_splitDraw_empty` and nonempty fibers via `FiberSliceSpec.toTokenSlice`. -/
def QuotedSpec.toQuoted (qs : QuotedSpec S c u g w B) : Quoted S c u g w B where
  law := qs.law
  fit := qs.fit
  code := qs.code
  price z initial hinit o := by
    by_cases hne : ∃ (t : Desc k q) (a : Bucket q) (r : Ticket),
        t ∈ members S.family c u ∧ qs.code t a r = z ∧
        pairOf (offsets k) t a r = (initial, o) ∧ S.family.mass t a r ≠ 0
    · obtain ⟨sp⟩ := qs.fiber z initial hinit o hne
      exact sp.toTokenSlice
    · refine TokenSlice.of_splitDraw_empty qs.code (pairOf (offsets k)) z (initial, o) _ ?_ hne
      exact mul_nonneg
        (mul_nonneg (by positivity) (guardCost_nonneg qs.posGuard _ o))
        (Finset.prod_nonneg fun i _ => (qs.law i).pos (z i))

/-- Direct `Slices` witness on a supported trace `u` from `QuotedSpec`. -/
theorem QuotedSpec.toSlices (live : supported S.family c u) (qs : QuotedSpec S c u g w B) :
    Nonempty (Slices S.family c (program (16 * 2 ^ k.val) q (guardRate g) w) u B
      (Finset (Fin q) × Offsets)) :=
  sourceSlices live qs.toQuoted

end QuotedAssembly

#print axioms FiberSliceSpec.toTokenSlice
#print axioms QuotedSpec.toQuoted
#print axioms QuotedSpec.toSlices
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
