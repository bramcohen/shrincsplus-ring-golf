import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A trace estimate for a normalized cyclic transfer. A column bound
alone would pay once for every state at the cut. Instead we propagate
an upper bound for each two-by-two minor. Pairs of paths which meet
have zero determinant from that point. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Scan
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]
abbrev Kernel (ι : Type*) := ι → ι → ℝ

def Minor (P D : Kernel ι) : Prop :=
  ∀ i j a b, P i a * P j b ≤ P i b * P j a + D a b

def Col (P : Kernel ι) : Prop := ∀ a, (∑ i, P i a) ≤ 1
def Pos (P : Kernel ι) : Prop := ∀ i a, 0 ≤ P i a

variable {P D : Kernel ι} {ε : ℝ}

theorem trace_le (hp : Pos P) (hc : Col P) (hm : Minor P D)
    (he : 0 ≤ ε) (hd : ∀ a b, D a b ≤ ε) :
    (∑ i, P i i) ≤ 1 + (Fintype.card ι : ℝ)^2 * ε := by
  classical
  have hx (i : ι) : ∃ a, ∀ b, P i b ≤ P i a := by
    obtain ⟨a,_,h⟩ := exists_max_image univ (P i) ⟨i,mem_univ _⟩
    exact ⟨a,fun b => h b (mem_univ b)⟩
  choose f hf using hx
  let s := ∑ i, P i (f i)
  have ht : (∑ i, P i i) ≤ s := sum_le_sum fun i _ => hf i i
  have hs : s * s ≤ s + (Fintype.card ι : ℝ)^2 * ε := by
    unfold s
    rw [sum_mul_sum]
    calc
      _ ≤ ∑ i, ∑ j, (P i (f i) * P j (f i) + ε) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        exact (hm i j (f i) (f j)).trans
          (add_le_add (mul_le_mul_of_nonneg_right (hf i (f j)) (hp _ _)) (hd _ _))
      _ ≤ ∑ i, (P i (f i) + (Fintype.card ι : ℝ) * ε) := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
        exact add_le_add_left (mul_le_of_le_one_right (hp _ _) (hc _)) _
      _ = _ := by rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; ring
  by_cases h : s ≤ 1
  · exact ht.trans (h.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he)))
  · exact ht.trans (by nlinarith [sq_nonneg (s-1)])

def step (P A : Kernel ι) : Kernel ι := fun i a => ∑ x, P i x * A x a

variable {A : Kernel ι}

theorem Pos.step_pos (hp : Pos P) (ha : Pos A) : Pos (step P A) :=
  fun i a => sum_nonneg fun x _ => mul_nonneg (hp i x) (ha x a)

theorem Col.step_col (hp : Col P) (ha : Col A) (hn : Pos A) : Col (step P A) := by
  intro a
  unfold step
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ => ?_) (ha a)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (hn _ _) (hp x)

variable [DecidableEq ι]

def pair (D A : Kernel ι) : Kernel ι :=
  fun a b => if a = b then 0 else ∑ x, ∑ y, D x y * A x a * A y b

theorem Minor.advance (hm : Minor P D) (ha : Pos A) :
    Minor (step P A) (pair D A) := by
  intro i j a b
  by_cases h : a = b
  · subst b
    simp [pair]
  rw [pair,if_neg h,step,step,step,step,sum_mul_sum,sum_mul_sum]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hx := mul_le_mul_of_nonneg_right (hm i j x y) (mul_nonneg (ha x a) (ha y b))
  linarith only [hx]

def apart (ι : Type*) [DecidableEq ι] : Kernel ι := fun a b => if a = b then 0 else 1

theorem minor_start (hp : Pos P) (hc : Col P) : Minor P (apart ι) := by
  have hu (i a) : P i a ≤ 1 :=
    (single_le_sum (f := fun x => P x a) (fun x _ => hp x a) (mem_univ i)).trans (hc a)
  intro i j a b
  by_cases h : a = b
  · subst b
    simp [apart]
  rw [apart,if_neg h]
  exact ((mul_le_of_le_one_right (hp i a) (hu j b)).trans (hu i a)).trans
    (le_add_of_nonneg_left (mul_nonneg (hp i b) (hp j a)))

theorem trace_steps (hp : Pos P) (hc : Col P) (L : List (Kernel ι))
    (ha : ∀ A ∈ L, Pos A ∧ Col A) (he : 0 ≤ ε)
    (hd : ∀ a b, L.foldl pair (apart ι) a b ≤ ε) :
    (∑ i, L.foldl step P i i) ≤ 1 + (Fintype.card ι : ℝ)^2 * ε := by
  suffices ∀ D, Minor P D → (∀ a b, L.foldl pair D a b ≤ ε) →
      (∑ i, L.foldl step P i i) ≤ 1 + (Fintype.card ι : ℝ)^2 * ε from
    this _ (minor_start hp hc) hd
  clear hd
  induction L generalizing P with
  | nil => exact fun _ hm hd => trace_le hp hc hm he hd
  | cons A L ih =>
    obtain ⟨hn,hu⟩ := ha A (by simp)
    intro D hm hd
    exact ih (hp.step_pos hn) (hc.step_col hu hn)
      (fun B hb => ha B (List.mem_cons_of_mem _ hb)) _ (hm.advance hn) hd

#print axioms trace_steps
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Scan
