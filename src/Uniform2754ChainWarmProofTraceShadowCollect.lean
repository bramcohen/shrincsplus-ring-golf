import Uniform2754ChainWarmProofTraceShadowRun

namespace WarmCore.Intake.Shadow.Row
open Finset

variable {σ : Type} {size : σ → ℕ} {x : σ}

def empty (size : σ → ℕ) (x : σ) : Row σ size x where
  count := 0
  source := fun _ => x
  edge := fun _ => ⟨size x, 0, 0, rfl, 0, le_rfl⟩
  fits := fun _ => rfl

theorem apply_empty (q : ℕ) (W : σ → ℚ) : (empty size x).applyQ q W = 0 := by
  simp [applyQ, empty]

def single (y : σ) (e : Edge (size x)) (h : e.s = size y) : Row σ size x where
  count := 1
  source := fun _ => y
  edge := fun _ => e
  fits := fun _ => h

theorem apply_single (y : σ) (e : Edge (size x)) (h : e.s = size y) (q : ℕ) (W : σ → ℚ) :
    (single (x := x) y e h).applyQ q W =
      W y * (((q-e.s).choose e.j * e.j.factorial : ℕ) : ℚ) * e.scale := by
  simp [applyQ, single]

def append (A B : Row σ size x) : Row σ size x where
  count := A.count + B.count
  source := fun i => if i < A.count then A.source i else B.source (i-A.count)
  edge := fun i => if i < A.count then A.edge i else B.edge (i-A.count)
  fits := by
    intro i
    split
    · exact A.fits _
    · exact B.fits _

theorem apply_append (A B : Row σ size x) (q : ℕ) (W : σ → ℚ) :
    (A.append B).applyQ q W = A.applyQ q W + B.applyQ q W := by
  simp only [applyQ, append, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [if_pos (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    simp only [if_neg (show ¬ A.count+i < A.count by omega), Nat.add_sub_cancel_left]

def collect (f : ℕ → Row σ size x) : ℕ → Row σ size x
  | 0 => empty size x
  | n+1 => (collect f n).append (f n)

theorem apply_collect (f : ℕ → Row σ size x) (n q : ℕ) (W : σ → ℚ) :
    (collect f n).applyQ q W = ∑ i ∈ range n, (f i).applyQ q W := by
  induction n with
  | zero => simp [collect, apply_empty]
  | succ n ih => rw [collect, apply_append, ih, sum_range_succ]

#print axioms apply_collect
end WarmCore.Intake.Shadow.Row
