import Uniform2754OrderedStartCount
import Uniform2754OrderedStartShift

namespace Uniform2754.OrderedStart.Pivot
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def corrections (q h : ℕ) (A : Finset J) (u : J → ℚ) :=
  ∑ R ∈ subsets A, (copies q h R.card : ℚ) * extra u R

/-- Each owner with nonzero excess is charged to one distinct marked slot.
Several slots may have the same owner. -/
theorem marked (Q : Finset I) (A : Finset J) (h : ℕ)
    (x : I → ℚ) (u : J → ℚ) (nn : ∀ j ∈ A, 0 ≤ u j)
    (slot : I → J) (owner : J → I)
    (live : ∀ i ∈ Q, x i ≠ 0 → slot i ∈ A ∧ owner (slot i) = i ∧ u (slot i) = x i) :
    ∑ S ∈ Q.powersetCard h, factor x S ≤
      (Q.card.choose h : ℚ) + corrections Q.card h A u := by
  let B := Q.filter fun i => x i ≠ 0
  have spec (i : I) (hi : i ∈ B) := live i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have inj : Set.InjOn slot ↑B := by
    intro i hi j hj eq
    exact (spec i hi).2.1.symm.trans ((congrArg owner eq).trans (spec j hj).2.1)
  have sub {R : Finset I} (hr : R ∈ subsets B) : R ⊆ B :=
    mem_powerset.mp (mem_filter.mp hr).1
  have inside : subsets B ⊆ subsets Q := by
    intro R hr
    exact mem_filter.mpr ⟨mem_powerset.mpr ((sub hr).trans (filter_subset _ _)),
      (mem_filter.mp hr).2⟩
  rw [total,corrections]
  apply add_le_add_right
  rw [←sum_subset inside]
  · have incl : (subsets B).image (image slot) ⊆ subsets A := by
      intro T hT
      obtain ⟨R,hr,rfl⟩ := mem_image.mp hT
      exact mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr
        fun i hi => (spec i (sub hr hi)).1),by
          rw [card_image_of_injOn (inj.mono (sub hr))]
          exact (mem_filter.mp hr).2⟩
    have one : Set.InjOn (image slot) ↑(subsets B) := by
      intro R hr T ht eq
      have back (V : Finset I) (hv : V ∈ subsets B) : (V.image slot).image owner = V := by
        rw [image_image]
        exact image_congr (g:=id) (fun i hi => (spec i (sub hv hi)).2.1) |>.trans image_id
      exact (back R hr).symm.trans ((congrArg (image owner) eq).trans (back T ht))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (fun R hr _ =>
      mul_nonneg (Nat.cast_nonneg _) (extraNN nn (mem_powerset.mp (mem_filter.mp hr).1))))
    rw [sum_image one]
    apply sum_le_sum
    intro R hr
    have ne : R.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hr).2)
    have eq (i : I) (hi : i ∈ R) : u (slot i) = x i := (spec i (sub hr hi)).2.2
    have eqMax : (R.image slot).sup' (ne.image slot) u = R.sup' ne x := by
      apply le_antisymm
      · apply sup'_le
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact (eq i hi).trans_le (le_sup' x hi)
      apply sup'_le
      intro i hi
      exact (eq i hi).symm.trans_le (le_sup' u (mem_image_of_mem slot hi))
    rw [card_image_of_injOn (inj.mono (sub hr)),extra,extra,dif_pos ne,
      dif_pos (ne.image slot),eqMax,prod_image (inj.mono (sub hr)),
      prod_congr rfl eq]
  intro R hr miss
  have z : ∃ i ∈ R, x i = 0 := by
    by_contra! nz
    exact miss (mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => mem_filter.mpr
      ⟨mem_powerset.mp (mem_filter.mp hr).1 hi,nz i hi⟩),(mem_filter.mp hr).2⟩)
  obtain ⟨i,hi,hz⟩ := z
  rw [extra,dif_pos (show R.Nonempty from ⟨i,hi⟩),prod_eq_zero hi hz,zero_div,mul_zero]

#print axioms marked
end
end Uniform2754.OrderedStart.Pivot
