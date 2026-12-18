import Uniform2754OrdinaryHistoryProbeSignedSpecial
import Uniform2754OrdinaryHistoryProbeSeamCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {B : Type} [DecidableEq B] {R : Finset Point} {D : ℚ}

structure Reach (R : Finset Point) (hit : Report R → Finset B) where
  common : Finset R
  extra : B → Finset R
  fixed : common.card ≤ 32
  localBound : ∀ q,(extra q).card ≤ 6
  dark : hit none = ∅
  support : ∀ a : Atom R,∀ b ∈ hit (some a),a.1 ∈ common ∨ a.1 ∈ extra b

theorem pointMass (D : ℚ) (s : R) :
    (∑ y : Pattern s.val,model R D (some ⟨s,y⟩))=1/D := by
  simp only [model,sum_const,card_univ,nsmul_eq_mul,Pattern]
  rw [Fintype.card_prod,PhysicalRanks.cardColumn]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [mul_comm (1020:ℚ),mul_div_cancel₀ _ (by positivity)]

variable {hit : Report R → Finset B} (r : Reach R hit)
include r
theorem Reach.compact (S : Finset B) :
    (r.common ∪ S.biUnion r.extra).card ≤ 32+6*S.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add r.fixed ((card_biUnion_le).trans ?_))
  simpa [mul_comm] using (sum_le_sum (s:=S) (fun q _ => r.localBound q))

theorem Reach.cost (hd : 0<D) (cover : R.card ≤ D) (S : Finset B) :
    (∑ x, if ∀ q ∈ S,q ∉ hit x then 0 else model R D x) ≤
       ((32:ℚ)+6*S.card)/D := by
  let T := r.common ∪ S.biUnion r.extra
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [r.dark,notMem_empty,not_false_eq_true,implies_true,if_true,zero_add,add_zero]
  have bound : (∑ s : R, if s ∈ T then 1/D else 0) ≤ ((32:ℚ)+6*S.card)/D := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have e : univ.filter (fun s : R => s ∈ T)=T := by ext;simp
    rw [e,←mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast r.compact S
  refine le_trans (sum_le_sum ?_) bound
  intro s _
  by_cases hs : s ∈ T
  · rw [if_pos hs,←pointMass (R:=R) D s]
    apply sum_le_sum
    intro y _
    split
    · exact modelLow hd cover _
    exact le_rfl
  rw [if_neg hs]
  apply sum_nonpos
  intro y _
  have q : ∀ b ∈ S,b ∉ hit (some ⟨s,y⟩) := by
    intro b hb x
    apply hs
    rcases r.support _ b x with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,h⟩)
  rw [if_pos q]
#print axioms Reach.cost
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
