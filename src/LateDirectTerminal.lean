import LateDirectEval
import Uniform2754ChainPrefixProofLastPage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open Finset Ending
noncomputable section
set_option maxHeartbeats 2400000

def terminalDot (J : TailTable) (A : RateTable 28) (k e l : ℕ) :=
  let f := fun o => total (fun s =>
    times (A e l o ⟨s%29,by omega⟩) (J o (k+e+l) s)) 29
  f true + f false

theorem terminalDot_eq (J : TailTable) (A : RateTable 28) (k e l : ℕ) :
    terminalDot J A k e l = contracted J A k e l := by
  have one (o : Bool) :
      total (fun s => times (A e l o ⟨s%29,by omega⟩) (J o (k+e+l) s)) 29 =
        ∑ t : Fin 29, A e l o t * J o (k+e+l) t.val := by
    rw [total_eq, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun t _ => ?_
    have ht : (⟨t.val%29,by omega⟩ : Fin 29) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    rw [times_eq, ht]
  simp only [terminalDot, one, contracted, Fintype.sum_bool]

def terminal (u b n k : ℕ) (L : List Packed.Pair) (J : TailTable) (A : RateTable 28) :=
  triangle u b n k L (n+1) (fun e l =>
    if k+e+l ≤ n then terminalDot J A k e l else 0)

theorem terminal_eq {u b n k : ℕ} (hu : Width u) (L : List Packed.Pair)
    (len : k+L.length ≤ n) (J : TailTable) (A : RateTable 28) :
    terminal u b n k L J A = Packed.branch u b n k L (contracted J A k) := by
  rw [terminal, triangle_eq, ← leftCut]
  refine sameBranch (Packed.denPos hu b) L len _ _ ?_
  intro e l h
  rw [if_pos (by omega : e+l < n+1), if_pos h, terminalDot_eq]

def sheet (b : Fin 11) (n : ℕ) (A : Library 28) (J : Window → TailTable)
    (F : ℕ → ℕ → TailTable) : Sheet where
  kept i w := terminal 16 b.val n w.k (Packed.detail 16 b.val n w) (J w) (A w.k i)
  other i k r := terminal 16 b.val n k (Packed.pool 16 b.val n k r) (F k r) (A k i)

variable {b : Fin 11} {n : ℕ}

theorem kept_eq (hb : 8 ≤ b.val) (u : ℕ) (A : Library 28) (J : Window → TailTable)
    (F : ℕ → ℕ → TailTable) (i : Bool) (w : Window) (hw : w.k+w.x+w.y+w.z ≤ n) :
    (sheet b n A J F).kept i w = (Ending.page b n u A J F).detailed i false w := by
  have size (a t m : ℕ) : (Packed.cohort (den 16 b.val) a t m).length = m := by
    cases m <;> simp [Packed.cohort]
  have len : w.k+(Packed.detail 16 b.val n w).length ≤ n := by
    simp only [Packed.detail, List.length_append, List.length_replicate, size]
    omega
  simp only [sheet, Ending.page, terminal_eq (Or.inl rfl : Width 16) _ len]
  have old : Packed.old 16 b.val = Packed.old u b.val := by
    funext j
    simp [Packed.old, num, show b.val ≠ 0 by omega, show ¬ b.val ≤ 2 by omega,
      show b.val ≠ 3 by omega, show b.val ≠ 4 by omega]
  have same : den 16 b.val = den u b.val := by
    simp [den, show ¬ b.val ≤ 2 by omega, show b.val ≠ 3 by omega, show b.val ≠ 4 by omega]
  simp only [Packed.branch, Packed.detail, old, same]

theorem other_eq (hb : 8 ≤ b.val) (u : ℕ) (A : Library 28) (J : Window → TailTable)
    (F : ℕ → ℕ → TailTable) (i : Bool) (k r : ℕ) (hk : k+r ≤ n) :
    (sheet b n A J F).other i k r = (Ending.page b n u A J F).pooled i false k r := by
  have len : k+(Packed.pool 16 b.val n k r).length ≤ n := by
    simp only [Packed.pool, List.length_append, List.length_replicate]
    omega
  simp only [sheet, Ending.page, terminal_eq (Or.inl rfl : Width 16) _ len]
  have old : Packed.old 16 b.val = Packed.old u b.val := by
    funext j
    simp [Packed.old, num, show b.val ≠ 0 by omega, show ¬ b.val ≤ 2 by omega,
      show b.val ≠ 3 by omega, show b.val ≠ 4 by omega]
  have same : den 16 b.val = den u b.val := by
    simp [den, show ¬ b.val ≤ 2 by omega, show b.val ≠ 3 by omega, show b.val ≠ 4 by omega]
  simp only [Packed.branch, Packed.pool, old, same]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
