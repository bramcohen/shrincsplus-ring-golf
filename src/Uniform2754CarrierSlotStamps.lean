import Uniform2754CarrierSlotParts
import Uniform2754CarrierSlotWords

/-! Split each physical stamp by membership in the returning set.
This recovers the split size word and the exact factorial-normalized fee. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
variable {n : ℕ}
set_option maxHeartbeats 1800000

def rateOf (v : Visit) : Rate := ⟨decide v.now,v.fee 1 true,v.fee 1 false⟩
def partOf (R : Finset (Fin n)) (v : Visit) (U : Finset (Fin n)) : Part :=
  ⟨rateOf v,(U∩R).card,(U\R).card⟩
def partsOf (R : Finset (Fin n)) (X : Stamps (Fin n)) :=
  X.map fun t => partOf R t.1 t.2

theorem part_marks (R U : Finset (Fin n)) (v : Visit) :
    (partOf R v U).marks = U.card := by
  rw [Part.marks,Nat.add_comm]
  exact card_sdiff_add_card_inter U R

theorem part_sizes (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    sizes (partsOf R X) = stType (splitMarks R X) := by
  induction X with
  | nil => rfl
  | cons t X ih =>
    obtain ⟨v,U⟩ := t
    change (partOf R v U).sizes ++ sizes (partsOf R X) = _
    rw [ih]
    rfl

theorem part_price (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    _root_.Uniform2754.CarrierSlot.price (partsOf R X) = stampFees R X / (perm (stType (splitMarks R X)) : ℚ) := by
  induction X with
  | nil => simp [_root_.Uniform2754.CarrierSlot.price,partsOf,stampFees,splitMarks,stType,perm]
  | cons t X ih =>
    obtain ⟨v,U⟩ := t
    change (partOf R v U).price * _root_.Uniform2754.CarrierSlot.price (partsOf R X) = _
    rw [ih,Part.price,div_mul_div_comm]
    simp only [partOf,rateOf,stampFees,splitMarks,stType,List.map_cons,perm,Nat.cast_mul,mul_assoc]

theorem part_early (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    draws false (stType (splitMarks R X)) + early (partsOf R X) = marks (partsOf R X) := by
  induction X with
  | nil => rfl
  | cons t X ih =>
    obtain ⟨v,U⟩ := t
    change draws false (stType (splitMarks R ((v,U)::X))) +
      ((partOf R v U).early + early (partsOf R X)) = (partOf R v U).marks + marks (partsOf R X)
    rw [splitMarks]
    generalize splitMarks R X = tail at *
    have card := card_sdiff_add_card_inter U R
    by_cases h : v.now <;>
      simp [draws,stType,Part.early,Part.marks,partOf,rateOf,h] at ih ⊢ <;> omega

theorem part_count (S : Finset (Fin n)) (X : Stamps (Fin n)) :
    (∑ i ∈ S, (Hybrid.stamped i X).length) =
      ((X.map fun t => (t.2 ∩ S).card).sum) := by
  induction X with
  | nil => simp [Hybrid.stamped]
  | cons t X ih =>
    obtain ⟨v,U⟩ := t
    have add (i : Fin n) : (Hybrid.stamped i ((v,U)::X)).length =
        (if i ∈ U then 1 else 0) + (Hybrid.stamped i X).length := by
      by_cases hi : i ∈ U <;> simp [Hybrid.stamped,hi,Nat.add_comm]
    simp only [add,sum_add_distrib,ih,List.map_cons,List.sum_cons,← sum_filter]
    rw [show S.filter (fun i => i ∈ U) = U ∩ S by ext; simp [and_comm]]
    simp

theorem part_totals (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    marks (partsOf R X) = ∑ i, (Hybrid.stamped i X).length ∧
    returns (partsOf R X) = ∑ i ∈ R, (Hybrid.stamped i X).length := by
  rw [part_count univ,part_count R]
  simp only [marks,returns,partsOf,List.map_map,Function.comp_def,part_marks,inter_univ]
  exact ⟨trivial,rfl⟩

#print axioms part_price
#print axioms part_totals
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
