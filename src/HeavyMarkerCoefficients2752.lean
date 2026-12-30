import HeavyMarkerLists2752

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

variable {X : Type} (w : X → ℕ)

def coefficient : ℕ → List X → ℚ
  | _, [] => 1
  | c, x :: xs => (w x : ℚ) / c * coefficient (c-8) xs

theorem nonneg (c : ℕ) (xs : List X) : 0 ≤ coefficient w c xs := by
  induction xs generalizing c with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (by positivity : 0 ≤ (w x : ℚ)/c) (ih _)

theorem positive (c : ℕ) (xs : List X) (h : 0 < coefficient w c xs) :
    ∀ x ∈ xs, 0 < w x := by
  induction xs generalizing c with
  | nil => simp
  | cons y ys ih =>
    rw [coefficient] at h
    have p : 0 < w y := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at h
    have q : 0 < coefficient w (c-8) ys := by
      by_contra! he
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact p
    exact ih _ q x m

theorem expand (n c : ℕ) (s : Finset X) (P : List X → ℚ) :
    FirstCover.choices w n c s P =
      ∑ xs ∈ lists n s, coefficient w c xs * P xs := by
  induction n generalizing c s P with
  | zero => simp [lists,FirstCover.choices,coefficient]
  | succ n ih =>
    rw [FirstCover.choices,lists,sum_image inj.injOn,Finset.sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun xs _ => ?_
    simp only [cons,coefficient,mul_assoc]

end MarkerTerms

#print axioms MarkerTerms.nonneg
#print axioms MarkerTerms.positive
#print axioms MarkerTerms.expand
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
