import Uniform2754ChainWarmProofTraceShadowRound

namespace WarmCore.Intake.Shadow.LinearRow
open Finset

variable {σ : Type}

/-- A one-entry row. -/
def atom (x : σ) (a : ℚ) (ha : 0 ≤ a) : LinearRow σ where
  count := 1
  src := fun _ => x
  coeff := fun _ => a
  pos := fun _ => ha

theorem eval_atom (x : σ) (a : ℚ) (ha : 0 ≤ a) (W : σ → ℚ) :
    (atom x a ha).eval W = W x * a := by simp [eval, atom]

def append (A B : LinearRow σ) : LinearRow σ where
  count := A.count + B.count
  src := fun i => if i < A.count then A.src i else B.src (i - A.count)
  coeff := fun i => if i < A.count then A.coeff i else B.coeff (i - A.count)
  pos := by
    intro i
    split
    · exact A.pos _
    · exact B.pos _

theorem eval_append (A B : LinearRow σ) (W : σ → ℚ) :
    (A.append B).eval W = A.eval W + B.eval W := by
  unfold eval
  simp only [append, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [if_pos (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    simp only [if_neg (show ¬ A.count+i < A.count by omega), Nat.add_sub_cancel_left]

/-- Flatten an indexed family of rows with possibly different lengths. -/
def batch (f : ℕ → LinearRow σ) : ℕ → LinearRow σ
  | 0 => ⟨0, (f 0).src, fun _ => 0, fun _ => le_rfl⟩
  | n+1 => (batch f n).append (f n)

theorem eval_batch (f : ℕ → LinearRow σ) (n : ℕ) (W : σ → ℚ) :
    (batch f n).eval W = ∑ i ∈ range n, (f i).eval W := by
  induction n with
  | zero => simp [batch, eval]
  | succ n ih => rw [batch, eval_append, ih, sum_range_succ]

theorem gap_batch (f : ℕ → LinearRow σ) (n : ℕ)
    (h : ∀ i < n, ∀ j, Gap 1 ((f i).coeff j)) :
    ∀ j, Gap 1 ((batch f n).coeff j) := by
  induction n with
  | zero => exact fun _ => Or.inl rfl
  | succ n ih =>
    intro j
    simp only [batch, append]
    split
    · exact ih (fun i hi => h i (by omega)) j
    · exact h n (by omega) _

#print axioms eval_batch
#print axioms gap_batch

end WarmCore.Intake.Shadow.LinearRow
