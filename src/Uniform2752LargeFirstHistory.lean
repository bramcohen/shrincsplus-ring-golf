import Uniform2752LargeFirstPrefix
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section
set_option autoImplicit false

variable {T : Type} [Fintype T]

def unmarked (A : Layer T) : Marked T where
  plain := A
  special := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => le_rfl,fun _ _ => le_rfl⟩

def pack (pre : List (Layer T)) (head : Marked T) (tail : List (Marked T)) :=
  pre.map unmarked ++ head :: tail

theorem unpack (b : Bool) (g : T → ℚ) (pre : List (Layer T)) (L : Marked T)
    (tail : List (Marked T)) (n : ℚ) (i : T) :
    exactPrefix b g pre L tail n i =
      n * value b g ((pack pre L tail).map Marked.plain) i +
        once b g (pack pre L tail) i := by
  induction pre generalizing i with
  | nil => rfl
  | cons A pre ih =>
    change act (matrix A b) (exactPrefix b g pre L tail n) i =
      n * act (matrix A b) (value b g ((pack pre L tail).map Marked.plain)) i +
      (act (matrix A b) (once b g (pack pre L tail)) i +
        act (matrix (unmarked A).special b) (value b g ((pack pre L tail).map Marked.plain)) i)
    simp only [act,ih,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases b <;> simp [matrix,unmarked] <;> ring

variable {S U : Type} [Fintype S] [Fintype U]

/-- Refine a block by the exact number of arrivals. -/
structure Pieces (S U : Type) [Fintype U] where
  block : Marked S
  x : Bool → S → S → U → ℚ
  y : Bool → S → S → U → ℚ
  normal : ∀ b i j, ∑ u, x b i j u = matrix block.plain b i j
  changed : ∀ b i j, ∑ u, y b i j u = matrix block.special b i j

def plainPath (b : Bool) (g : S → ℚ) :
    {n : ℕ} → (Fin n → Pieces S U) → S → (Fin n → S) → (Fin n → U) → ℚ
  | 0, _, i, _, _ => g i
  | _+1, B, i, t, u => (B 0).x b i (t 0) (u 0) *
      plainPath b g (fun z => B z.succ) (t 0) (fun z => t z.succ) (fun z => u z.succ)

def changedPath (b : Bool) (g : S → ℚ) :
    {n : ℕ} → (Fin n → Pieces S U) → S → (Fin n → S) → (Fin n → U) → ℚ
  | 0, _, _, _, _ => 0
  | _+1, B, i, t, u => (B 0).x b i (t 0) (u 0) *
      changedPath b g (fun z => B z.succ) (t 0) (fun z => t z.succ) (fun z => u z.succ) +
    (B 0).y b i (t 0) (u 0) *
      plainPath b g (fun z => B z.succ) (t 0) (fun z => t z.succ) (fun z => u z.succ)

theorem head_sum {n : ℕ} (a : S → U → ℚ) (f : S → (Fin n → S) → (Fin n → U) → ℚ) :
    (∑ s : Fin (n+1) → S, ∑ u : Fin (n+1) → U, a (s 0) (u 0) *
      f (s 0) (fun z => s z.succ) (fun z => u z.succ)) =
    ∑ j, (∑ v, a j v) * (∑ t, ∑ u, f j t u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S))
    (fun s => ∑ u : Fin (n+1) → U, a (s 0) (u 0) *
      f (s 0) (fun z => s z.succ) (fun z => u z.succ)),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => U))
    (fun u => a j (u 0) * f j t (fun z => u z.succ)),Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,← mul_sum,← sum_mul]

theorem plain_sum (b : Bool) (g : S → ℚ) {n : ℕ} (B : Fin n → Pieces S U) (i : S) :
    (∑ s, ∑ u, plainPath b g B i s u) =
      value b g ((List.ofFn fun z => (B z).block).map Marked.plain) i := by
  induction n generalizing i with
  | zero => simp [plainPath,value]
  | succ n ih =>
    simp only [plainPath]
    rw [head_sum ((B 0).x b i) (fun j => plainPath b g (fun z => B z.succ) j)]
    simp only [Pieces.normal,ih,List.ofFn_succ,List.map_cons,value,act]

theorem changed_sum (b : Bool) (g : S → ℚ) {n : ℕ} (B : Fin n → Pieces S U) (i : S) :
    (∑ s, ∑ u, changedPath b g B i s u) = once b g (List.ofFn fun z => (B z).block) i := by
  induction n generalizing i with
  | zero => simp [changedPath,once]
  | succ n ih =>
    simp only [changedPath,sum_add_distrib]
    rw [head_sum ((B 0).x b i) (fun j => changedPath b g (fun z => B z.succ) j),
        head_sum ((B 0).y b i) (fun j => plainPath b g (fun z => B z.succ) j)]
    simp only [Pieces.normal,Pieces.changed,ih,plain_sum,List.ofFn_succ,once,act]

def historyCost (b : Bool) (v g : S → ℚ) (normal : ℚ) {n : ℕ}
    (B : Fin n → Pieces S U) (s : Fin (n+1) → S) (u : Fin n → U) :=
  v (s 0) * (normal * plainPath b g B (s 0) (fun z => s z.succ) u +
    changedPath b g B (s 0) (fun z => s z.succ) u)

theorem history_sum (b : Bool) (v g : S → ℚ) (normal : ℚ) {n : ℕ} (B : Fin n → Pieces S U) :
    (∑ s, ∑ u, historyCost b v g normal B s u) =
      exactMarked v g normal (List.ofFn fun z => (B z).block) b := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S))
    (fun s => ∑ u, historyCost b v g normal B s u),Fintype.sum_prod_type]
  simp only [historyCost,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,← mul_sum,
    sum_add_distrib,plain_sum,changed_sum,exactMarked]

#print axioms unpack
#print axioms history_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
