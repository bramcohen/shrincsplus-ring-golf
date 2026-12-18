import Uniform2754ChainRepairPhysicalFactorial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

abbrev Sizes := List (Bool × ℕ)

def draws (h : Bool) : Sizes → ℕ
  | [] => 0
  | (w,m)::xs => (if h=w then m else 0) + draws h xs

def perm : Sizes → ℕ
  | [] => 1
  | (_,m)::xs => m.factorial * perm xs

def labelings (A B : Finset I) : Sizes → Finset (List (Finset I))
  | [] => {[]}
  | (w,m)::xs => ((if w then A else B).powersetCard m).biUnion fun U =>
    (labelings (if w then A\U else A) (if w then B else B\U) xs).image (List.cons U)

theorem counting (A B : Finset I) (xs : Sizes) :
    (labelings A B xs).card * (perm xs * (A.card - draws true xs).factorial *
      (B.card - draws false xs).factorial) ≤ A.card.factorial * B.card.factorial := by
  induction xs generalizing A B with
  | nil => simp [labelings,draws,perm]
  | cons t xs ih =>
    obtain ⟨w,m⟩ := t
    rw [labelings]
    refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul]
    let D := if w then A else B
    let C := (if w then A.card-m else A.card).factorial *
      (if w then B.card else B.card-m).factorial
    refine le_trans (b:=(∑ _ ∈ D.powersetCard m,C*m.factorial)) (sum_le_sum ?_) ?_
    · intro U hu
      obtain ⟨inc,size⟩ := mem_powersetCard.mp hu
      refine le_trans (Nat.mul_le_mul_right _ card_image_le) ?_
      have bound := Nat.mul_le_mul_right m.factorial
        (ih (if w then A\U else A) (if w then B else B\U))
      cases w <;> simp only [D,Bool.false_eq_true,if_false,if_true] at inc <;>
        simp only [C,draws,perm,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
          card_sdiff_of_subset inc,size,Nat.zero_add,Nat.sub_add_eq] at bound ⊢ <;>
        exact le_trans (le_of_eq (by ring)) bound
    rw [sum_const,smul_eq_mul,card_powersetCard]
    by_cases h : m≤D.card
    · have e := Nat.choose_mul_factorial_mul_factorial h
      cases w <;> simp only [D,C,Bool.false_eq_true,if_false,if_true] at e ⊢
      · rw [←e]; exact le_of_eq (by ring)
      · rw [←e]; exact le_of_eq (by ring)
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),zero_mul]
    exact Nat.zero_le _

#print axioms counting
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

