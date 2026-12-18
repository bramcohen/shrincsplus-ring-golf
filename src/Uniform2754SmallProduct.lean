import Uniform2754SmallProject
import Uniform2754SmallReceipt
namespace Uniform2754.Small.Digits
open Finset ChainActive Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Paired.ChainHistory
open scoped Classical
noncomputable section
attribute [local instance] kindFinite
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option exponentiation.threshold 50000
variable {J : Type} [Fintype J] [DecidableEq J]

def atom (s : ℕ) (on : Bool) (y : Kind) : ℤ :=
  (if y = .one then (cell:ℤ) else 1) *
  (if y = .two then (cell:ℤ)^(s+1) else 1) *
  (if y = .one ∨ y = .two then 1 else if on then 1 else 0)

theorem atoms (s : ℕ) (on : Bool) (y : J → Kind) (hs : Fintype.card J = s) :
    ∏ j, atom s on (y j) =
      if on = true ∨ population y .one + population y .two = s then
        monomial s (population y .one) (population y .two) else 0 := by
  have last : (∏ j, (if y j = .one ∨ y j = .two then (1:ℤ) else if on then 1 else 0)) =
      if on = true ∨ population y .one + population y .two = s then 1 else 0 := by
    cases on with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, false_or, ↓reduceIte]
      by_cases ok : ∀ j, y j = .one ∨ y j = .two
      · have full : population y .one + population y .two = s := by
          simp only [population,card_filter,←sum_add_distrib]
          rw [←hs,← card_univ,card_eq_sum_ones]
          apply sum_congr rfl;intro j _
          rcases ok j with h|h <;> simp [h]
        simp [full,ok]
      push Not at ok
      obtain ⟨i,ha,hb⟩ := ok
      have pos : 0 < size y (y i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have bal := sizes y
      have lt : population y .one + population y .two ≠ s := by
        change size y .one + size y .two ≠ s
        cases e : y i <;> rw [e] at pos <;> first | contradiction | omega
      rw [if_neg lt]
      exact prod_eq_zero (mem_univ i) (by simp [ha,hb])
  unfold atom
  rw [prod_mul_distrib,last,prod_mul_distrib,←prod_filter,←prod_filter,prod_const,prod_const]
  split <;> simp [monomial,population]

def lane (s : ℕ) (on : Bool) (e : Kind → ℕ) : ℤ := ∑ c, (e c:ℤ) * atom s on c
def poly (s : ℕ) (on : Bool) (e : J → Kind → ℕ) := ∏ j, lane s on (e j)

theorem expand (s : ℕ) (on : Bool) (e : J → Kind → ℕ) (hs : Fintype.card J = s) :
    poly s on e = ∑ y : J → Kind, if on = true ∨ population y .one + population y .two = s then
      ((∏ j, e j (y j):ℕ):ℤ) * monomial s (population y .one) (population y .two) else 0 := by
  unfold poly lane
  rw [Fintype.prod_sum (κ:=fun _ : J => Kind)]
  apply sum_congr rfl;intro y _
  rw [prod_mul_distrib,atoms s on y hs,Nat.cast_prod]
  split <;> simp

theorem triple (s : ℕ) (on : Bool) (e : Kind → ℕ)
    (h : e .fresh = 0 ∧ e .older = 0 ∧ e .free = 0) :
    lane s on e = (if on then (e .center:ℤ) else 0) +
      (e .one:ℤ)*cell + (e .two:ℤ)*(cell:ℤ)^(s+1) := by
  have u : (univ : Finset Kind) = {.center,.one,.two,.fresh,.older,.free} := rfl
  unfold lane
  rw [u]
  cases on <;> simp [atom,h.1,h.2.1,h.2.2] <;> ring

#print axioms expand
#print axioms triple
end
end Uniform2754.Small.Digits
