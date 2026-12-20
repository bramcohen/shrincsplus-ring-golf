import Uniform2754IncompletePrefixReducedTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def singleUse (w : Outline → ℚ) (o : Outline) :=
  if o.pattern.degree = o.pattern.route.length then w o else 0

theorem singlePair (m q : ℕ) (w : Outline → ℚ) (y : ℤ) (u v : List Spot)
    (nd : (u++v).Nodup) {a : ℚ} (nn : 0 ≤ a)
    (cap : ∀ s ∈ permitted q y (u,v), s = ∅ →
      (∀ z ∈ u++v, m ≤ z.1) → w (built y (u,v) s) ≤ a) :
    billPairs m q (singleUse w) y (u,v) ≤ a := by
  let S := permitted q y (u,v)
  have sum : (∑ s ∈ S, if s = ∅ then a else 0) ≤ a := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    exact nn
  unfold billPairs
  refine le_trans (sum_le_sum ?_) sum
  intro s hs
  have sub : s ⊆ (u++v).toFinset := (mem_filter.mp (mem_filter.mp hs).1).2.1.1
  have pos : 0 ≤ if s = ∅ then a else 0 := by split <;> first | exact nn | exact le_rfl
  rw [activePrice]
  split
  · rename_i age
    rw [singleUse]
    split
    · rename_i eq
      change ((u++v).toFinset \ s).card = (u++v).length at eq
      have size := card_le_card sub
      rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nd] at eq
      rw [List.toFinset_card_of_nodup nd] at size
      have empty : s = ∅ := card_eq_zero.mp (by omega)
      rw [if_pos empty]
      exact cap s hs empty age
    exact pos
  exact pos

#print axioms singlePair
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
