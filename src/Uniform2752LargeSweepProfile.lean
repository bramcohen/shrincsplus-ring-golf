import Uniform2752LargeSweepGate
import Uniform2752LargeSweepLimits
import Uniform2752LargeSweepRank
import Uniform2752LargeSweepIndex
import Mathlib.Algebra.BigOperators.Fin
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
noncomputable section
set_option autoImplicit false
open Finset
/-- A block refined by one additional finite coordinate. -/
structure Refined (X Y : Type) [Fintype Y] where
  block : Block X
  part : X → X → Fin 30 → Y → ℚ
  total : ∀ i j d, ∑ y, part i j d y = block.mass i j d

variable {X Y : Type} [Fintype Y]

def fixedMass (g : X → ℚ) :
    {n : ℕ} → (Fin n → Refined X Y) → X → Trace X n → (Fin n → Y) → ℚ
  | 0, _, i, _, _ => g i
  | _+1, B, i, t, y => (B 0).part i (t 0).1 (t 0).2 (y 0) *
      fixedMass g (fun b => B b.succ) (t 0).1 (fun b => t b.succ) (fun b => y b.succ)

theorem sum_fixed (g : X → ℚ) {n : ℕ} (B : Fin n → Refined X Y)
    (i : X) (t : Trace X n) :
    ∑ y : Fin n → Y, fixedMass g B i t y = productMass g (fun b => (B b).block) i t := by
  induction n generalizing i with
  | zero => simp [fixedMass,productMass]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y))
      (fun y => fixedMass g B i t y), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,fixedMass,Fin.cons_zero,Fin.cons_succ,← mul_sum,
      ih,← sum_mul,Refined.total,productMass]
end
noncomputable section
set_option autoImplicit false
open Finset
/-- The entry of the two capped matrices uses exactly one of the two
limits. The prices, including the rank expansion, are held fixed. -/
theorem matrix_entry (B : Block (Fin 30)) (p e : ℕ) (hp : p ≤ e)
    (upper : Bool) (c h : Fin 30) :
    matrix (splitBlock p e B) upper c h =
      ∑ d : Fin 30, if d.val ≤ (if upper then e else p) then B.mass c h d else 0 := by
  cases upper
  · simp only [matrix,splitBlock,Bool.false_eq_true,if_false,add_zero]
    refine sum_congr rfl fun d _ => ?_
    by_cases t : d.val ≤ p
    · simp [t,t.trans hp]
    · simp [t]
  · simp only [matrix,splitBlock,if_true,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases t : d.val ≤ p <;> simp [t]

/-- The samples at (c,h,m) share a target word across the four slots.
Their mass includes the arrival factor and the average over the target. -/
structure Words (X : Type) where
  samples : Fin 30 → Fin 30 → Fin 15 → Finset X
  miss : X → Finset (Fin 4)
  mass : X → ℚ
  rate : Fin 4 → ℚ
  hm : ∀ x, 0 ≤ mass x
  hr : ∀ i, 0 ≤ rate i

variable {X : Type}

def Words.entry (w : Words X) (c h : Fin 30) (m : Fin 15) :=
  rankCost (w.samples c h m) w.mass w.miss w.rate

theorem Words.nonneg (w : Words X) (c h : Fin 30) (m : Fin 15) : 0 ≤ w.entry c h m :=
  rank_nonneg _ _ _ _ (fun x _ => w.hm x) w.hr

def Words.block (w : Words X) (k : Fin 3) (b : Fin 11) :=
  byArrivals k b w.entry w.nonneg

open scoped Classical in
theorem Words.capped (w : Words X) (k : Fin 3) (b : Fin 11) (p e : ℕ) (hp : p ≤ e)
    (upper : Bool) (c h : Fin 30) :
    matrix (splitBlock p e (w.block k b)) upper c h =
      ∑ m, if feasible b c h m ∧ c.val + m.val ≤ h.val +
        (if b.val < 9 then (if upper then e else p) + allowance k b else 29)
        then ∑ x ∈ w.samples c h m, w.mass x * ∏ i ∈ w.miss x, w.rate i else 0 := by
  rw [matrix_entry _ _ _ hp,Words.block,capped_arrivals]
  simp only [Words.entry,rank_eq]
end
noncomputable section
set_option autoImplicit false
open Finset
variable {X Y : Type} [Fintype Y]

theorem fixed_factor (g : X → ℚ) {n : ℕ} (B : Fin n → Refined X Y)
    (s : Fin (n+1) → X) (t : Trace X n) (y : Fin n → Y)
    (next : ∀ b, s b.succ = (t b).1) :
    fixedMass g B (s 0) t y = g (s (Fin.last n)) *
      ∏ b, (B b).part (s b.castSucc) (t b).1 (t b).2 (y b) := by
  induction n with
  | zero => simp [fixedMass]
  | succ n ih =>
    have step := ih (fun b => B b.succ) (fun b => s b.succ)
      (fun b => t b.succ) (fun b => y b.succ) (fun b => next b.succ)
    rw [next 0] at step
    rw [fixedMass,step,Fin.prod_univ_succ,← mul_assoc,← mul_assoc]
    rw [mul_comm ((B 0).part _ _ _ _)]
    rfl

abbrev ArrivalProfile := Fin 11 → Fin 15

def validProfile (k : Fin 3) (h : History) (y : ArrivalProfile) : Prop :=
  ∀ b, feasible b (previousCount h b) (h.2 b).1 (y b) ∧
    exitIndex k b (previousCount h b) (h.2 b).1 (y b) = (h.2 b).2

def state (h : History) (b : Fin 12) : Fin 30 :=
  if hz : b.val = 0 then h.1 else (h.2 ⟨b.val-1,by omega⟩).1

theorem state_next (h : History) (b : Fin 11) :
    state h b.succ = (h.2 b).1 := by simp [state]

theorem state_prev (h : History) (b : Fin 11) :
    state h b.castSucc = previousCount h b := by rfl

open scoped Classical in
def Words.refineBlock {X : Type} (w : Words X) (k : Fin 3) (b : Fin 11) :
    Refined (Fin 30) (Fin 15) where
  block := w.block k b
  part c h d m := if feasible b c h m ∧ exitIndex k b c h m = d then w.entry c h m else 0
  total _ _ _ := rfl

theorem word_product {X : Type} (k : Fin 3) (w : Fin 11 → Words X)
    (g : Fin 30 → ℚ) (h : History) (y : ArrivalProfile) (hy : validProfile k h y) :
    fixedMass g (fun b => (w b).refineBlock k b) h.1 h.2 y =
      g (h.2 10).1 * ∏ b, (w b).entry (previousCount h b) (h.2 b).1 (y b) := by
  refine (fixed_factor g (fun b => (w b).refineBlock k b) (state h) h.2 y (state_next h)).trans ?_
  apply congrArg (g (h.2 10).1 * ·)
  refine prod_congr rfl fun b _ => ?_
  rw [state_prev]
  exact if_pos (hy b)

theorem invalid_zero {X : Type} (k : Fin 3) (w : Fin 11 → Words X)
    (g : Fin 30 → ℚ) (h : History) (y : ArrivalProfile) (hy : ¬ validProfile k h y) :
    fixedMass g (fun b => (w b).refineBlock k b) h.1 h.2 y = 0 := by
  refine (fixed_factor g (fun b => (w b).refineBlock k b) (state h) h.2 y (state_next h)).trans ?_
  obtain ⟨b,hb⟩ := not_forall.mp hy
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ b)
  rw [state_prev]
  exact if_neg hb
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
