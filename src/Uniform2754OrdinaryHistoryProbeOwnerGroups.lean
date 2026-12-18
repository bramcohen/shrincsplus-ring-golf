import Uniform2754OrdinaryHistoryProbeOwnerFiber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem subPairs (h : Disjoint S T) (f : Finset N → ℚ) :
    (∑ x ∈ (S ∪ T).powerset,f x) =
      ∑ x ∈ S.powerset,∑ y ∈ T.powerset,f (x ∪ y) := by
  have res : (∑ z ∈ S.powerset ×ˢ T.powerset,f (z.1 ∪ z.2)) =
      ∑ x ∈ S.powerset,∑ y ∈ T.powerset,f (x ∪ y) := sum_product _ _ _
  rw [←res]
  symm
  refine sum_bij' (fun z _ => z.1 ∪ z.2) (fun x _ => (x ∩ S,x ∩ T)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨x,y⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp x) (mem_powerset.mp y))
  · intro x _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro z hz
    obtain ⟨x,y⟩ := mem_product.mp hz
    have a := mem_powerset.mp x
    have b := mem_powerset.mp y
    apply Prod.ext
    · ext i
      exact ⟨fun u => (mem_union.mp (mem_inter.mp u).1).resolve_right
        (fun v => disjoint_left.mp h (mem_inter.mp u).2 (b v)),
        fun u => mem_inter.mpr ⟨mem_union_left _ u,a u⟩⟩
    ext i
    exact ⟨fun u => (mem_union.mp (mem_inter.mp u).1).resolve_left
      (fun v => disjoint_left.mp h (a v) (mem_inter.mp u).2),
      fun u => mem_inter.mpr ⟨mem_union_right _ u,b u⟩⟩
  intro x hx
  rw [←inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hx)]

abbrev Eval := ℕ → ℕ → ℚ
def payout (S : Finset N) (w : N → ℚ) (z : N → ℕ) (f : Eval) :=
  ∑ x ∈ S.powerset,(∏ i ∈ x,w i) * f x.card (∑ i ∈ x,z i)

theorem payoutJoin (h : Disjoint S T) (w : N → ℚ) (z : N → ℕ) (f : Eval) :
    payout (S ∪ T) w z f =
      payout S w z (fun i j => payout T w z (fun k l => f (i+k) (j+l))) := by
  unfold payout
  rw [subPairs h]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  have e := h.mono (mem_powerset.mp hx) (mem_powerset.mp hy)
  rw [card_union_of_disjoint e,prod_union e,sum_union e,mul_assoc]

#print axioms payoutJoin
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
