import Uniform2754HighSourceOrderedEventOrdPinGrouped
import Uniform2754HighSourceOrderedEventOrdPinRaw

/-! Retain only groups of at least two pins when the schedule pays
for all singleton branches. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset RunChain ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {N n : ℕ} {R : ℕ → Slice} {b : ℕ → ℚ} {E : Field}
  {I : Finset (Family N)} {cap : Family N → ℝ}

def shared (R : ℕ → Slice) (E : Field) (N : ℕ) (A : Finset Pin) :=
  (bundles R (fun _ => 0) A E N).coeff A

def clusters (I : Finset (Family N)) :=
  (groups I (pinsOf 0)).filter fun A => 2 ≤ A.card

local notation "J" => (fun Y : Family N => ForestJoint.joint R b (pinsOf 0 Y) E N)
local notation "raw" => rawSolo R E

theorem shared_bound (he : ∀ t x, 0 ≤ E t x) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, R t = ∅ ∨ ∃ y, R t = {y}) (hi : I ⊆ middle R N n)
    (hc : ∀ Y ∈ I, price b raw Y ∅ ≤ cap Y) :
    ∑ Y ∈ I, excess J cap Y ≤
      ∑ A ∈ clusters I, shared R E N A * forced R b raw N n A := by
  have hr (p : Pin) : 0 ≤ raw p := by
    unfold rawSolo
    split
    · exact he _ _
    · exact orph_nonneg he _ _
  have ht : SplitBound J b raw (shared R E N) I := by
    intro Y hy
    refine joint_raw_le he hb _ _ hR ?_
    intro p hp
    obtain ⟨i,x,hx,rfl⟩ := mem_pinsOf.mp hp
    have h := (RunChain.support (Q := Y) (mem_insert_of_mem (hi hy))).1
    have hn : 9 < i.val := by
      by_contra! hl
      rw [h i hl] at hx
      exact notMem_empty _ hx
    simp only [zero_add]
    omega
  have peel (A : Finset Pin) := peel_forest (R := R) A N he (fun _ => le_rfl : ∀ _ : ℕ, (0:ℚ) ≤ 0)
  have hw (A : Finset Pin) : 0 ≤ shared R E N A := coeff_nonneg (peel A).rest A
  apply (grouped_bound (cap := cap) hb hr hw hi ht).trans
  have hz : ∑ Y ∈ I, excess (fun Y => shared R E N ∅ * price b raw Y ∅) cap Y = 0 := by
    refine sum_eq_zero fun Y hy => ?_
    rw [excess,shared,(peel ∅).empty,one_mul,max_eq_right (sub_nonpos.mpr (hc Y hy))]
  rw [hz,zero_add]
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro A ha hn
  have hl : A.card < 2 := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨ha,h⟩))
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr ((mem_groups _ _).mp ha).1)
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  rw [shared,(peel {p}).single,zero_mul]

#print axioms shared_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
