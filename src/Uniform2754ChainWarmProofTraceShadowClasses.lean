import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
A fine index contains the state and the absolute falling-factorial degree.
The class map may change at each step. Its output normally keeps the live
count and degree, so a final linear price is constant on each class.
-/

namespace WarmCore.Intake.Shadow
open Finset

variable {α β κ ν : Type} [DecidableEq κ] [DecidableEq ν]

def classSum (I : Finset α) (cls : α → κ) (W : α → ℚ) (c : κ) : ℚ :=
  ∑ x ∈ I, if cls x = c then W x else 0

def transfer (I : Finset α) (W : α → ℚ) (M : α → β → ℚ) (y : β) :=
  ∑ x ∈ I, W x * M x y

/-- A weighted sum can be evaluated after grouping if the weight depends
only on the class. The support can include empty classes. -/
theorem regroup (I : Finset α) (C : Finset κ) (f : α → κ)
    (cover : ∀ x ∈ I, f x ∈ C) (W : α → ℚ) (v : κ → ℚ) :
    ∑ x ∈ I, W x * v (f x) = ∑ c ∈ C, classSum I f W c * v c := by
  simp only [classSum, sum_mul]
  rw [sum_comm (s := C)]
  apply sum_congr rfl
  intro x hx
  simp only [ite_mul, zero_mul, sum_ite_eq, if_pos (cover x hx)]

theorem class_price_le {I : Finset α} {C : Finset κ} {f : α → κ}
    (cover : ∀ x ∈ I, f x ∈ C) {W v : α → ℚ} {A V : κ → ℚ}
    (hw : ∀ x ∈ I, 0 ≤ W x) (hv : ∀ x ∈ I, v x ≤ V (f x))
    (hA : ∀ c ∈ C, classSum I f W c ≤ A c) (hV : ∀ c ∈ C, 0 ≤ V c) :
    ∑ x ∈ I, W x * v x ≤ ∑ c ∈ C, A c * V c := by
  calc
    _ ≤ ∑ x ∈ I, W x * V (f x) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hv x hx) (hw x hx)
    _ = _ := regroup I C f cover W V
    _ ≤ _ := sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hA c hc) (hV c hc)

/-- Sum over the destination class before taking a maximum over the
source class. Both M and the stored class masses may be rounded upwards. -/
theorem class_transfer_le {I : Finset α} {C : Finset κ} {f : α → κ}
    (cover : ∀ x ∈ I, f x ∈ C) (J : Finset β) (g : β → ν)
    {W : α → ℚ} {A : κ → ℚ} {P : α → β → ℚ} {M : κ → ν → ℚ} (b : ν)
    (hw : ∀ x ∈ I, 0 ≤ W x) (hA : ∀ c ∈ C, classSum I f W c ≤ A c)
    (hM : ∀ c ∈ C, 0 ≤ M c b)
    (hmax : ∀ x ∈ I, classSum J g (P x) b ≤ M (f x) b) :
    classSum J g (transfer I W P) b ≤ transfer C A M b := by
  have he : classSum J g (transfer I W P) b =
      ∑ x ∈ I, W x * classSum J g (P x) b := by
    simp only [classSum, transfer, Finset.mul_sum]
    rw [sum_comm (s := I)]
    apply sum_congr rfl
    intro y _
    by_cases h : g y = b <;> simp [h]
  rw [he]
  exact class_price_le (V := fun c => M c b) cover hw hmax hA hM

#print axioms class_transfer_le
/-- Certificate conditions. Each support and partition can change with n.
The fine update can be an inequality, e.g. when some paths are dropped. -/
structure ClassRun (steps : ℕ) (I : ℕ → Finset α) (C : ℕ → Finset κ)
    (f : ℕ → α → κ) (P : ℕ → α → α → ℚ) (M : ℕ → κ → κ → ℚ)
    (W : ℕ → α → ℚ) (A : ℕ → κ → ℚ) : Prop where
  cover : ∀ n ≤ steps, ∀ x ∈ I n, f n x ∈ C n
  nonneg : ∀ n ≤ steps, ∀ x ∈ I n, 0 ≤ W n x
  initial : ∀ c ∈ C 0, classSum (I 0) (f 0) (W 0) c ≤ A 0 c
  fine : ∀ n < steps, ∀ y ∈ I (n+1), W (n+1) y ≤ transfer (I n) (W n) (P n) y
  pos : ∀ n < steps, ∀ b ∈ C (n+1), ∀ c ∈ C n, 0 ≤ M n c b
  envelope : ∀ n < steps, ∀ b ∈ C (n+1), ∀ x ∈ I n,
    classSum (I (n+1)) (f (n+1)) (P n x) b ≤ M n (f n x) b
  coarse : ∀ n < steps, ∀ b ∈ C (n+1), transfer (C n) (A n) (M n) b ≤ A (n+1) b

variable {steps : ℕ} {I : ℕ → Finset α} {C : ℕ → Finset κ} {f : ℕ → α → κ}
    {P : ℕ → α → α → ℚ} {M : ℕ → κ → κ → ℚ} {W : ℕ → α → ℚ} {A : ℕ → κ → ℚ}

theorem ClassRun.dominates (H : ClassRun steps I C f P M W A) (n : ℕ) (hn : n ≤ steps) :
    ∀ b ∈ C n, classSum (I n) (f n) (W n) b ≤ A n b := by
  induction n with
  | zero => exact H.initial
  | succ n ih =>
    intro b hb
    have hl := Nat.le_of_succ_le hn
    refine le_trans ?_ ((class_transfer_le (H.cover n hl) _ _ b (H.nonneg n hl)
      (ih hl) (H.pos n hn b hb) (H.envelope n hn b hb)).trans (H.coarse n hn b hb))
    apply sum_le_sum
    intro y hy
    split
    · exact H.fine n hn y hy
    · exact le_rfl

theorem ClassRun.readout (H : ClassRun steps I C f P M W A) {v : α → ℚ} {V : κ → ℚ}
    (hv : ∀ x ∈ I steps, v x ≤ V (f steps x)) (hV : ∀ c ∈ C steps, 0 ≤ V c) :
    ∑ x ∈ I steps, W steps x * v x ≤ ∑ c ∈ C steps, A steps c * V c :=
  class_price_le (H.cover _ le_rfl) (H.nonneg _ le_rfl) hv
    (H.dominates steps le_rfl) hV

#print axioms ClassRun.dominates
#print axioms ClassRun.readout
end WarmCore.Intake.Shadow
