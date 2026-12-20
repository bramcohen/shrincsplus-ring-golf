import Uniform2754ChainWarmProofTraceShadowClasses
import Uniform2754ChainWarmProofTraceShadowRun

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type} {size : σ → ℕ} {N : ℕ}

/-- In the grouped calculation an index stores the absolute degree, so
classes may mix states of different touched counts. -/
def atDegree (size : σ → ℕ) (K : σ → ℕ → ℚ) (x : σ × ℕ) : ℚ :=
  if size x.1 ≤ x.2 then K x.1 (x.2-size x.1) else 0

def Supports (size : σ → ℕ) (N : ℕ) (K : σ → ℕ → ℚ) (I : Finset (σ × ℕ)) : Prop :=
  ∀ x d, size x + d ≤ N → K x d ≠ 0 → (x, size x + d) ∈ I

variable [DecidableEq σ]

/-- A column is the push of one unit of mass. -/
def basisMass (size : σ → ℕ) (x : σ × ℕ) (s : σ) (d : ℕ) : ℚ :=
  if x = (s, size s + d) then 1 else 0

def fineMatrix (R : (y : σ) → Row σ size y) (N : ℕ) (x y : σ × ℕ) : ℚ :=
  atDegree size (fun z => (R z).nextK N (basisMass size x)) y

theorem fineMatrix_nonneg (R : (y : σ) → Row σ size y) (N : ℕ) (x y : σ × ℕ) :
    0 ≤ fineMatrix R N x y := by
  unfold fineMatrix atDegree
  split
  · apply Row.nextK_nonneg
    intro s d
    unfold basisMass
    split <;> simp
  · exact le_rfl

variable {I : Finset (σ × ℕ)} {K : σ → ℕ → ℚ}

theorem Supports.recover (h : Supports size N K I) (s : σ) (d : ℕ) (hd : size s+d ≤ N) :
    ∑ x ∈ I, atDegree size K x * basisMass size x s d = K s d := by
  simp only [basisMass, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split
  · simp [atDegree]
  next hn => exact (not_not.mp (fun hne => hn (h s d hd hne))).symm

theorem Supports.nextK (h : Supports size N K I) {y : σ} (R : Row σ size y)
    (u : ℕ) (hu : size y+u ≤ N) :
    (∑ x ∈ I, atDegree size K x * R.nextK N (basisMass size x) u) = R.nextK N K u := by
  simp only [Row.nextK, pushK, Finset.mul_sum]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro d _
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro l hl
  by_cases he : u = (R.edge i).drop + d - l
  · simp only [if_pos he, ← mul_assoc, ← sum_mul]
    by_cases hj : l ≤ (R.edge i).j
    · have hf := R.fits i
      have hb := (R.edge i).balance
      have hl' := mem_range.mp hl
      rw [h.recover _ _ (by omega)]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hj)]
  · simp [he]

theorem Supports.transfer_eq (h : Supports size N K I) (R : (y : σ) → Row σ size y)
    (y : σ × ℕ) (hy : y.2 ≤ N) :
    transfer I (atDegree size K) (fineMatrix R N) y =
      atDegree size (fun z => (R z).nextK N K) y := by
  by_cases hv : size y.1 ≤ y.2
  · unfold transfer fineMatrix
    simp only [atDegree, if_pos hv]
    exact h.nextK (R y.1) _ (by omega)
  · simp [transfer, fineMatrix, atDegree, hv]

#print axioms Supports.transfer_eq
/-- It suffices to provide the coarse inequalities, a finite support for
each stage, and an upper envelope for the columns of fineMatrix. -/
theorem formalClassRun {κ : Type} [DecidableEq κ] (steps : ℕ)
    (rows : ℕ → (y : σ) → Row σ size y) (seed : σ → ℕ → ℚ)
    (hs : ∀ y d, 0 ≤ seed y d) (I : ℕ → Finset (σ × ℕ)) (C : ℕ → Finset κ)
    (f : ℕ → σ × ℕ → κ) (M : ℕ → κ → κ → ℚ) (A : ℕ → κ → ℚ)
    (supp : ∀ n ≤ steps, Supports size N (formalRun rows N seed n) (I n))
    (cap : ∀ n ≤ steps, ∀ y ∈ I n, y.2 ≤ N)
    (cover : ∀ n ≤ steps, ∀ x ∈ I n, f n x ∈ C n)
    (initial : ∀ c ∈ C 0, classSum (I 0) (f 0) (atDegree size seed) c ≤ A 0 c)
    (pos : ∀ n < steps, ∀ b ∈ C (n+1), ∀ c ∈ C n, 0 ≤ M n c b)
    (envelope : ∀ n < steps, ∀ b ∈ C (n+1), ∀ x ∈ I n,
      classSum (I (n+1)) (f (n+1)) (fineMatrix (rows n) N x) b ≤ M n (f n x) b)
    (coarse : ∀ n < steps, ∀ b ∈ C (n+1), transfer (C n) (A n) (M n) b ≤ A (n+1) b) :
    ClassRun steps I C f (fun n => fineMatrix (rows n) N) M
      (fun n => atDegree size (formalRun rows N seed n)) A where
  cover := cover
  nonneg := by
    intro n _ x _
    unfold atDegree
    split
    · exact formalRun_nonneg rows N hs _ _ _
    · exact le_rfl
  initial := initial
  fine := by
    intro n hn y hy
    rw [(supp n (by omega)).transfer_eq (rows n) y (cap _ hn _ hy)]
    exact le_rfl
  pos := pos
  envelope := envelope
  coarse := coarse

#print axioms formalClassRun
end WarmCore.Intake.Shadow
