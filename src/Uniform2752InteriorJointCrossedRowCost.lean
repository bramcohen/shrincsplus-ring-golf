import Uniform2752InteriorJointMode
import Uniform2752InteriorJointCross

/-! JointCrossedRowCost2752 (carbon-2 M13-M16 handoff §4.2, M14). The
singleton envelope: for any upper pair `U b f mode n j m`, the needs
`{U b f mode n j m}` are populated, their envelope is `U` itself, they are
paid when each `U` fits its raw fee, and a physical row whose side pairs lie
below `U` is a `RowCost` for that envelope.

Hypotheses and what discharges them:
* `fit` (in `singlePaid`): `U b f mode n j m` fits `rawFee den j m M n` for
  every stored operator; from M13's core-plus-tail bound via `overflowFit`.
* `pos`, `live`, `below` (in `singleRow`): the physical weights of one row are
  nonnegative, live, and their side pairs lie below `U`; from M13. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {k : Fin 3} {q : ℕ}

abbrev Upper := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Pair

def singleNeeds (U : Upper) : Dated.Needs := fun b f d n h m => {U b f d n h m}

theorem singlePopulated (U : Upper) : Dated.Populated (singleNeeds U) :=
  fun _ _ _ _ _ _ => singleton_nonempty _

theorem singleEnvelope (U : Upper) (b f d n h : ℕ) (m : Bool) :
    Dated.envelope (singleNeeds U) (singlePopulated U) b f d n h m = U b f d n h m := by
  change Dated.peak {U b f d n h m} _ = _
  unfold Dated.peak
  simp only [sup'_singleton]

theorem singleCross (p : Pair) (a : Allowance) (h : Fits p a) : Dated.Cross {p} a := by
  intro x hx y hy
  rw [mem_singleton.mp hx, mem_singleton.mp hy]
  exact h

theorem singlePaid (c : Case) (a : Dated.Data) (U : Upper)
    (fit : ∀ b < 11, ∀ x ∈ a.flags b, ∀ p ∈ (0,x.plain)::(Dated.flagSrc c b x).locals,
      ∀ n h m, Fits (U b x.f p.1 n h m) (Dated.rawFee a.den h m p.2 n)) :
    Dated.RawPaid c a (singleNeeds U) :=
  fun b hb x hx p hp n h m => singleCross _ _ (fit b hb x hx p hp n h m)

/-- The overflow form of a fit: a core allowance plus nonnegative quiet and
loud tail parts whose sum is at most the tail allowance. -/
theorem overflowFit (a : Allowance) (tq tl : ℚ) (hq : 0 ≤ tq) (hl : 0 ≤ tl)
    (tail : tq + tl ≤ a.tail) : Fits ⟨a.left + tq, a.right + tl⟩ a := by
  refine fits_of_overflow ?_
  change max (a.left + tq - a.left) 0 + max (a.right + tl - a.right) 0 ≤ a.tail
  rw [add_sub_cancel_left, add_sub_cancel_left, max_eq_left hq, max_eq_left hl]
  exact tail

theorem singleRow (S : Source k q) (c : Case) (U : Upper) (b : ℕ) (s : State) (d : ℕ)
    (v : State → ℚ) (pos : ∀ x, 0 ≤ v x)
    (live : ∀ x, v x ≠ 0 → EdgeLive (supported S.family c) b s x)
    (below : ∀ j m, (sidePair addr b rightBit v (mark b s) j m).Below
      (U b (addr b s).flag (opMode c.2.2 b d) (index b s.2.2.1.val) j m)) :
    RowCost S c (Dated.envelope (singleNeeds U) (singlePopulated U)) b s d v where
  pos := pos
  live := live
  paid j m := by
    rw [singleEnvelope]
    exact below j m

/-- A pair below a sum over a filtered range: one summand dominates. -/
theorem belowSum {ι : Type} (T : Finset ι) (i : ι) (hi : i ∈ T) (f g : ι → ℚ)
    (hf : ∀ x ∈ T, 0 ≤ f x) (hg : ∀ x ∈ T, 0 ≤ g x) (l r : ℚ) (p : Pair)
    (le : p.Below ⟨l + f i, r + g i⟩) :
    p.Below ⟨l + ∑ x ∈ T, f x, r + ∑ x ∈ T, g x⟩ :=
  ⟨le.1.trans (add_le_add_left (single_le_sum hf hi) l),
   le.2.trans (add_le_add_left (single_le_sum hg hi) r)⟩

#print axioms singlePopulated
#print axioms singleEnvelope
#print axioms singlePaid
#print axioms overflowFit
#print axioms singleRow
#print axioms belowSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
