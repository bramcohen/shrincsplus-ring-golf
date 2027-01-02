import HeavyHeadList2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

def Numbered (D : X → ℕ) :=
  ∀ b ∈ B.choices, Set.BijOn D (B.footprint b) (range (B.footprint b).card)

def Quoted (p : X → ℚ) (R : ℚ) :=
  ∀ b ∈ B.choices, ∀ x ∈ B.footprint b, p x ≤ R

def clipped (p : X → ℚ) (D : X → ℕ) (x : X) :=
  max 0 ((p x - D x) / 2048)

theorem ranked {D : X → ℕ} {p : X → ℚ} {R : ℚ}
    (num : B.Numbered D) (cap : B.Quoted p R) (b : PairKey) (hb : b ∈ B.choices) :
    ∏ x ∈ B.footprint b, clipped p D x ≤ Model.falling R 2048 (B.footprint b).card := by
  let v : X → ℚ := fun x => max (p x - D x) 0
  have eq (x : X) : clipped p D x = v x / 2048 := by
    unfold clipped v
    rw [max_comm,div_eq_mul_inv (max _ _),max_mul_of_nonneg _ _ (by norm_num),
      zero_mul,div_eq_mul_inv]
  simp_rw [eq]
  exact Model.falling_bound _ (by norm_num) (num b hb) (fun _ => le_max_right _ _)
    (fun x hx => max_le_max (sub_le_sub (cap b hb x hx) le_rfl) le_rfl)

theorem ranked_sum {D : X → ℕ} {p : X → ℚ} {R : ℚ}
    (num : B.Numbered D) (cap : B.Quoted p R)
    (F : Finset X → ℚ) (nn : ∀ U, 0 ≤ F U) :
    (∑ U ∈ (Head.model B.principal).Mon 0,
      Head.weight B.principal (clipped p D) U * F U) ≤
    ∑ b ∈ B.choices, B.mass b * Model.falling R 2048 (B.footprint b).card *
      F (B.footprint b) := by
  simp only [Head.weight,mul_assoc]
  rw [B.pair_sum (fun U => (∏ x ∈ U, clipped p D x) * F U)]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (B.ranked num cap b hb) (nn _)) (B.scheme.nn (front b))

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.ranked
#print axioms MarkerTerms.Menus.Book.ranked_sum
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
