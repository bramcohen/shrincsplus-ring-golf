import Uniform2754IncompleteSideDegreeVector
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward

namespace Boundary

variable {α : Type} {D : Cover.Band Spot} {S : Finset Spot} {gap stop : ℤ}
  {last : α → ℚ} {arc extra : ℤ → Spot → α → ℚ}
  {K J : Spot → (α → ℚ) → α → ℚ}

def augment (D : Cover.Band Spot) (arc extra : ℤ → Spot → α → ℚ)
    (r : ℤ) (z : Spot) (s : α) :=
  arc r z s + if D.left z ≤ 0 then extra r z s else 0

theorem interior {r a : ℤ} (ha : 0 < a) :
    priceAtState D S gap stop last (augment D arc extra) r a =
      priceAtState D S gap stop last arc r a := by
  funext s
  unfold priceAtState
  split
  · rfl
  refine sum_congr rfl fun z hz => ?_
  have pos := ha.trans_le (mem_filter.mp hz).2
  rw [augment,if_neg (not_le.mpr pos),add_zero]

theorem extend (base : StateTable D S gap stop K last arc) (hg : 0 ≤ gap)
    (agree : ∀ z ∈ S, D.right z ≤ stop → 0 < D.left z → J z = K z)
    (nn : ∀ r, 0 ≤ r → r < stop → ∀ z ∈ outgoing D S gap stop r, D.left z ≤ 0 →
      ∀ s, 0 ≤ extra r z s)
    (pay : ∀ r, 0 ≤ r → r < stop → ∀ z ∈ outgoing D S gap stop r, D.left z ≤ 0 →
      ∀ s, let v := priceAtState D S gap stop last arc (D.right z) (r+gap+1)
           J z v s ≤ K z v s + extra r z s) :
    StateTable D S gap stop J last (augment D arc extra) := by
  refine ⟨base.terminal,?_,?_⟩
  · intro r lo hi z hz s
    unfold augment
    refine add_nonneg (base.nonneg r lo hi z hz s) ?_
    split
    · rename_i h
      exact nn r lo hi z hz h s
    exact le_rfl
  intro r lo hi z hz s
  rw [interior (show 0 < r+gap+1 by omega),augment]
  have cap := base.covers r lo hi z hz s
  split
  · rename_i h
    exact (pay r lo hi z hz h s).trans (add_le_add cap le_rfl)
  rename_i h
  obtain ⟨mem,live⟩ := mem_filter.mp hz
  rw [agree z mem live.1.2 (lt_of_not_ge h),add_zero]
  exact cap

theorem root (s : α) :
    priceAtState D S gap stop last (augment D arc extra) 0 0 s ≤
      priceAtState D S gap stop last arc 0 0 s +
        ∑ z ∈ (outgoing D S gap stop 0).filter (fun z => D.left z = 0), extra 0 z s := by
  unfold priceAtState
  by_cases h : (0:ℤ) = stop
  · subst stop
    have none : outgoing D S gap 0 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have live := (mem_filter.mp hz).2
      exact (not_lt_of_ge live.1.2) live.2.2
    simp [none]
  simp only [if_neg h,augment,sum_add_distrib,←sum_filter,filter_filter]
  have same (z : Spot) : (0 ≤ D.left z ∧ D.left z ≤ 0) ↔ D.left z = 0 := by omega
  simp only [same,le_refl]

#print axioms extend
#print axioms root
end Boundary
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
