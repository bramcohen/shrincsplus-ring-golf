import Uniform2754OrdinaryHistoryProbeSeamReport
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

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}
  {R : Finset Point} {D : ℚ}

def model (R : Finset Point) (D : ℚ) : Report R → ℚ
  | none => 1 - R.card/D
  | some r => (1/D)/(2^(8-r.1.val.1.val) * 1020)

theorem modelLow (h : 0<D) (cover : R.card ≤ D) (x : Report R) : 0 ≤ model R D x := by
  cases x with
  | none =>
    rw [model]
    exact sub_nonneg.mpr ((div_le_iff₀ h).mpr (by simpa using cover))
  | some x => rw [model];positivity

theorem modelMass (R : Finset Point) (D : ℚ) : (∑ x,model R D x) = 1 := by
  have sumAt (s : R) : (∑ y : Pattern s.val,model R D (some ⟨s,y⟩))=1/D := by
    simp only [model,sum_const,card_univ,nsmul_eq_mul,Pattern]
    rw [Fintype.card_prod,PhysicalRanks.cardColumn]
    simp only [
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_comm (1020:ℚ),mul_div_cancel₀ _ (by positivity)]
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp_rw [sumAt]
  rw [model,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

theorem freqTotal (R : Finset Point) (p : X → Path) (U : Finset X) :
    (∑ x,frequency R p U x) = (U.card:ℚ) := by
  simp only [frequency,←sum_div,←sum_boole]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,nsmul_eq_mul,mul_one]
  rw [card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem modelCap (h : Law p w U A) (hd : 0<D)
    (front : ∀ s ∈ R,frontier w s.1.val s.2)
    (x : Report R) (hx : x ≠ none) :
    frequency R p U x ≤ (D * A true) * model R D x := by
  obtain _|r := x
  · contradiction
  refine (freqCap (r:=r) h (front _ r.1.property)).trans (le_of_eq ?_)
  rw [model,←mul_div_assoc,←mul_div_assoc,mul_one,mul_comm D,mul_div_cancel_right₀ _ hd.ne']

#print axioms freqTotal
#print axioms modelMass
#print axioms modelCap
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
