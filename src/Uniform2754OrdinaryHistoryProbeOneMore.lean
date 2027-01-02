import Uniform2754OrdinaryHistoryProbeCutMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Sparse
section
section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

def transport (d : X) (p q : X → ℚ) (x y : X) : ℚ :=
  if x = d then q y - (if y = d then 0 else p y) else if x = y then p x else 0

theorem raiseDark (d : X) (p q : I → X → ℚ) (fee : (I → X) → ℚ)
    (p0 : ∀ i x, 0 ≤ p i x) (qd : ∀ i, 0 ≤ q i d)
    (eq : ∀ i, ∑ x,p i x = ∑ x,q i x) (dom : ∀ i x, x ≠ d → p i x ≤ q i x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y) :
    (∑ x, fee x * ∏ i,p i (x i)) ≤ (∑ y, fee y * ∏ i,q i (y i)) := by
  let T := fun i => transport d (p i) (q i)
  have ep (i : I) (x : X) : p i x = ∑ y, T i x y := by
    by_cases h : x = d
    · subst x
      have e (y : X) : (if y = d then 0 else p i y) = p i y - (if y = d then p i y else 0) := by
        split <;> simp
      simp only [T,transport,if_true,e,sum_sub_distrib,←eq]
      simp
    simp [T,transport,h]
  have eq' (i : I) (y : X) : q i y = ∑ x, T i x y := by
    have e (x : X) : T i x y =
        (if x = d then q i y - (if y = d then 0 else p i y) else 0) +
        (if x = y then (if y = d then 0 else p i y) else 0) := by
      by_cases h : x = y
      · subst x
        by_cases g : y = d <;> simp [T,transport,g]
      simp [T,transport,h]
    simp [e,sum_add_distrib]
  simp_rw [ep,eq',←show ∀ (x : I → X), (∑ y : I → X, ∏ i,T i (x i) (y i)) =
       ∏ i,∑ a,T i (x i) a from fun x => (Fintype.prod_sum (fun i y => T i (x i) y)).symm]
  have e (y : I → X) : (∏ i,∑ a,T i a (y i)) = ∑ x : I → X, ∏ i,T i (x i) (y i) :=
    Fintype.prod_sum (fun i x => T i x (y i))
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro x _
  by_cases h : ∀ i,x i = d ∨ x i = y i
  · apply mul_le_mul_of_nonneg_right (growth x y h)
    apply prod_nonneg
    intro i _
    dsimp [T,transport]
    split_ifs with _ b
    · rw [b,sub_zero];exact qd i
    · exact sub_nonneg.mpr (dom _ _ b)
    · exact p0 _ _
    · exact le_rfl
  push Not at h
  obtain ⟨i,u,v⟩ := h
  have t : (∏ i,T i (x i) (y i)) = 0 := prod_eq_zero (mem_univ i) (by simp [T,transport,u,v])
  simp [t]
end

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

def dark (d x : X) : ℚ := if x = d then 1 else 0
def chooseP (z : ℚ) (b : Bool) : ℚ := if b then z else 1-z
def gate (d : X) (u : X → ℚ) (b : Bool) (x : X) : ℚ := if b then u x else dark d x
def paid (d : X) (u : X → ℚ) (fee : (I → X) → ℚ) (a : I → Bool) :=
  ∑ x,fee x * ∏ i,gate d u (a i) (x i)

theorem weighted (d : X) (u : X → ℚ) (z : I → ℚ) (p : I → X → ℚ)
    (fee : (I → X) → ℚ)
    (u0 : 0 ≤ u d) (um : ∑ x,u x = 1)
    (z0 : ∀ i,0 ≤ z i) (z1 : ∀ i,z i ≤ 1)
    (p0 : ∀ i x,0 ≤ p i x) (pm : ∀ i,∑ x,p i x = 1)
    (dom : ∀ i x,x ≠ d → p i x ≤ z i * u x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y) :
    (∑ x,fee x * ∏ i,p i (x i)) ≤
    ∑ a : I → Bool,paid d u fee a * ∏ i,chooseP (z i) (a i) := by
  let q := fun i x => ∑ b : Bool,gate d u b x * chooseP (z i) b
  have e (i : I) (x : X) : q i x = z i * u x + (1 - z i) * dark d x := by
    simp [q,Fintype.sum_bool,gate,chooseP,mul_comm]
  have t (i : I) : 0 ≤ q i d := by
    rw [e]
    exact add_nonneg (mul_nonneg (z0 i) u0) (mul_nonneg (sub_nonneg.mpr (z1 i)) (by simp [dark]))
  have m (i : I) : ∑ x,p i x = ∑ x,q i x := by
    simp_rw [e]
    rw [pm,sum_add_distrib,←mul_sum,←mul_sum,um]
    simp [dark]
  have c (i : I) (x : X) (h : x ≠ d) : p i x ≤ q i x := by
    rw [e]
    simpa [dark,h] using dom i x h
  refine le_trans (raiseDark d p q fee p0 t m c growth) (le_of_eq ?_)
  have prodEq (x : I → X) : (∏ i,q i (x i)) = ∑ a : I → Bool,∏ i,
      gate d u (a i) (x i) * chooseP (z i) (a i) :=
    Fintype.prod_sum (fun i b => gate d u b (x i) * chooseP (z i) b)
  simp_rw [prodEq,mul_sum,prod_mul_distrib]
  rw [sum_comm]
  simp [paid,sum_mul,mul_assoc]
end

section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
theorem capped (d : X) (u : X → ℚ) (z M : I → ℚ) (p : I → X → ℚ)
    (fee : (I → X) → ℚ) (tbl : (I → Bool) → ℚ)
    (u0 : ∀ x,0 ≤ u x) (um : ∑ x,u x = 1)
    (z0 : ∀ i,0 ≤ z i) (z1 : ∀ i,z i ≤ 1)
    (p0 : ∀ i x,0 ≤ p i x) (pm : ∀ i,∑ x,p i x ≤ M i)
    (dom : ∀ i x,x ≠ d → p i x ≤ M i * (z i * u x))
    (f0 : ∀ x,0 ≤ fee x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y)
    (tab : ∀ a,paid d u fee a ≤ tbl a) :
    (∑ x,fee x * ∏ i,p i (x i)) ≤
    (∏ i,M i) * ∑ a : I → Bool,tbl a * ∏ i,chooseP (z i) (a i) := by
  have m0 (i : I) : 0 ≤ M i := (sum_nonneg fun x _ => p0 i x).trans (pm i)
  let q := fun i x => if x = d then 1 - (∑ y, p i y) / M i + p i d / M i else p i x / M i
  have om (i : I) : (∑ y,p i y) / M i ≤ 1 := by
    by_cases h : M i = 0
    · simp [h]
    exact (div_le_iff₀ (lt_of_le_of_ne (m0 i) (Ne.symm h))).mpr (by simpa using pm i)
  have q0 (i : I) (x : X) : 0 ≤ q i x := by
    dsimp [q]
    split
    · exact add_nonneg (sub_nonneg.mpr (om i)) (div_nonneg (p0 _ _) (m0 i))
    exact div_nonneg (p0 _ _) (m0 i)
  have qm (i : I) : ∑ x,q i x = 1 := by
    have e (x : X) : q i x = (if x=d then 1-(∑ y,p i y)/M i else 0) + p i x / M i := by
      by_cases h : x=d <;> simp [q,h]
    simp_rw [e]
    rw [sum_add_distrib,←sum_div]
    simp
  have qd (i : I) (x : X) (h : x ≠ d) : q i x ≤ z i * u x := by
    dsimp [q]
    rw [if_neg h]
    by_cases e : M i = 0
    · have t := dom i x h
      have w : 0 ≤ u x → 0 ≤ z i * u x := mul_nonneg (z0 i)
      simp [e]
      exact w (u0 x)
    rw [div_le_iff₀ (lt_of_le_of_ne (m0 i) (Ne.symm e)),mul_comm]
    exact dom i x h
  have cp (i : I) (x : X) : p i x ≤ M i * q i x := by
    by_cases e : M i = 0
    · rw [e,zero_mul]
      exact (single_le_sum (f:=p i) (fun y _ => p0 i y) (mem_univ x)).trans ((pm i).trans e.le)
    dsimp [q]
    split
    · rename_i h
      subst x
      rw [mul_add,mul_div_cancel₀ _ e]
      exact le_add_of_nonneg_left (mul_nonneg (m0 i) (sub_nonneg.mpr (om i)))
    rw [mul_div_cancel₀ _ e]
  refine le_trans (b := (∏ i,M i) * ∑ x,fee x * ∏ i,q i (x i)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun i _ => p0 i _) (fun i _ => cp i _)) (f0 x)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => m0 i)
  refine (weighted d u z q fee (u0 d) um z0 z1 q0 qm qd growth).trans ?_
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right (tab a)
  apply prod_nonneg
  intro i _
  unfold chooseP
  split
  · exact z0 i
  exact sub_nonneg.mpr (z1 i)
end

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

def extendOne (d : X) (u : X → ℚ) (M b : ℚ) (f : X → ℚ) :=
  M * f d + b * ((∑ x,u x * f x) - f d)

theorem single (d : X) (p u : X → ℚ) (M b : ℚ) (f : X → ℚ)
    (mass : ∑ x,p x ≤ M) (um : ∑ x,u x = 1)
    (cap : ∀ x,x ≠ d → p x ≤ b * u x) (f0 : 0 ≤ f d)
    (more : ∀ x,f d ≤ f x) :
    (∑ x,p x * f x) ≤ extendOne d u M b f := by
  have e : (∑ x,p x * f x) = (∑ x,p x) * f d + ∑ x,p x * (f x-f d) := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
    ring
  have h : (∑ x,u x * f x) - f d = ∑ x,u x * (f x-f d) := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,um,one_mul]
  rw [e,extendOne,h,mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_right mass f0)
  apply sum_le_sum
  intro x _
  by_cases hx : x=d
  · simp [hx]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap x hx) (sub_nonneg.mpr (more x))

def oneBill (d : X) (u : X → ℚ) (M b : ℚ) (fee : X → (I → X) → ℚ) (a : I → Bool) :=
  extendOne d u M b fun x => paid d u (fee x) a

theorem oneMore (d : X) (u : X → ℚ) (z M : I → ℚ) (p : I → X → ℚ)
    (fee : X → (I → X) → ℚ)
    (u0 : ∀ x,0 ≤ u x) (um : ∑ x,u x = 1)
    (z0 : ∀ i,0 ≤ z i) (z1 : ∀ i,z i ≤ 1)
    (p0 : ∀ i x,0 ≤ p i x) (pm : ∀ i,∑ x,p i x ≤ M i)
    (dom : ∀ i x,x ≠ d → p i x ≤ M i * (z i * u x))
    (f0 : ∀ x a,0 ≤ fee x a)
    (growth : ∀ w x y, (∀ i,x i = d ∨ x i = y i) → fee w x ≤ fee w y)
    (q : X → ℚ) (W b : ℚ) (q0 : ∀ x,0 ≤ q x) (mass : ∑ x,q x ≤ W)
    (cap : ∀ x,x ≠ d → q x ≤ b * u x) (more : ∀ x a,fee d a ≤ fee x a) :
    (∑ x,q x * ∑ y,fee x y * ∏ i,p i (y i)) ≤
    (∏ i,M i) * ∑ a : I → Bool,oneBill d u W b fee a * ∏ i,chooseP (z i) (a i) := by
  have h (x : X) := capped d u z M p (fee x) (paid d u (fee x))
    u0 um z0 z1 p0 pm dom (f0 x) (growth x) (fun _ => le_rfl)
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q0 x)) ?_
  simp_rw [←mul_assoc,show ∀ x, q x * (∏ i,M i) = (∏ i,M i) * q x from fun _ => mul_comm _ _,mul_assoc]
  rw [←mul_sum]
  have m0 (i : I) : 0 ≤ M i := (sum_nonneg fun x _ => p0 i x).trans (pm i)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => m0 i)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  simp_rw [←mul_assoc,←sum_mul]
  apply mul_le_mul_of_nonneg_right
  · have g (x : I → X) : 0 ≤ ∏ i,gate d u (a i) (x i) := by
      apply prod_nonneg
      intro i _
      unfold gate dark
      split_ifs <;> first | exact u0 _ | norm_num
    apply single d q u W b (fun x => paid d u (fee x) a) mass um cap
    · exact sum_nonneg fun x _ => mul_nonneg (f0 d x) (g x)
    intro y
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (more y x) (g x)
  apply prod_nonneg
  intro i _
  unfold chooseP
  split
  · exact z0 i
  exact sub_nonneg.mpr (z1 i)
end Sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
