import Uniform2752LargeFirstRuns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Rank

/-- The first differing bit on or after entry. The result 4 means survival. -/
def firstDiff (r : ℕ) : (n : ℕ) → ℕ → (Fin n → Bool) → ℕ
  | 0, s, _ => s
  | n+1, s, w => if r ≤ s ∧ w 0 = true then s else
    firstDiff r n (s+1) (fun i => w i.succ)

def diffSum (r : ℕ) (p : ℕ → ℚ) (n s : ℕ) :=
  ∑ w, p (firstDiff r n s w)

theorem diff_step (r : ℕ) (p : ℕ → ℚ) (n s : ℕ) :
    diffSum r p (n+1) s =
      (if r ≤ s then 2^n * p s else diffSum r p n (s+1)) + diffSum r p n (s+1) := by
  unfold diffSum
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    (fun w => p (firstDiff r (n+1) s w)),Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases a : r ≤ s <;>
    simp [firstDiff,Fin.consEquiv_apply,a,nsmul_eq_mul]

theorem diff_zero (r : ℕ) (p : ℕ → ℚ) (s : ℕ) :
    diffSum r p 0 s = p s := by
  simp [diffSum,firstDiff]

theorem diff_counts (r : Fin 5) (p : ℕ → ℚ) :
    diffSum r.val p 4 0 =
      2^r.val * p 4 + ∑ i : Fin 4,
        if r.val ≤ i.val then ((8 / 2^(i.val-r.val) : ℕ) : ℚ) * p i.val else 0 := by
  fin_cases r <;>
    norm_num [Fin.sum_univ_succ,diff_step,diff_zero] <;> ring

theorem diff_spec (r n s d : ℕ) (w : Fin n → Bool) (lo : s ≤ d) (hi : d ≤ s+n)
    (entry : r ≤ d)
    (hit : ∀ i : Fin n, r ≤ s+i.val → s+i.val ≤ d → (w i = true ↔ s+i.val = d)) :
    firstDiff r n s w = d := by
  induction n generalizing s with
  | zero => rw [firstDiff]; omega
  | succ n ih =>
    rw [firstDiff]
    split
    · next h =>
      have eq := (hit 0 (by simpa using h.1) (by simpa using lo)).mp h.2
      simpa using eq
    · next h =>
      have ne : s ≠ d := by
        intro e
        apply h
        exact ⟨by omega,(hit 0 (by simp;omega) (by simp;omega)).mpr (by simp [e])⟩
      refine ih _ _ (by omega) (by omega) ?_
      intro i he hd
      have eq : s+1+i.val = s+i.succ.val := by rw [Fin.val_succ]; omega
      rw [eq] at he hd ⊢
      exact hit i.succ he hd

def lookupRun (r : ℕ) (t y : Digits) (d : ℕ) :=
  if hd : d < 4 then stops r t y ⟨d,hd⟩ else stays r t y

def priceRun (p : Miss → Bool → ℚ) (x : Run) := p x.miss x.carry

theorem branch_sum (r : Fin 5) (t : Digits) (y : Letter) (p : Miss → Bool → ℚ) :
    (y.mult : ℚ) * diffSum r.val (fun d => priceRun p (lookupRun r.val t y.digits d)) 4 0 =
      ((branch r.val t y).map (fun x => (x.mult : ℚ) * priceRun p x)).sum := by
  have sm (u : ℕ) (d : Fin 4) : (stops u t y.digits d).mult = 8 / 2^(d.val-u) := rfl
  have ym (u : ℕ) : (stays u t y.digits).mult = 2^u := rfl
  rw [diff_counts]
  have fr : List.finRange 4 = [0,1,2,3] := by decide
  fin_cases r <;>
    simp [Fin.sum_univ_succ,branch,fr,lookupRun,priceRun,sm,ym] <;> ring

def relative (t : Fin 4 → Bool) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun w i := xor (t i) (w i)
  invFun w i := xor (t i) (w i)
  left_inv w := by funext i; change xor (t i) (xor (t i) (w i)) = w i; cases t i <;> cases w i <;> rfl
  right_inv w := by funext i; change xor (t i) (xor (t i) (w i)) = w i; cases t i <;> cases w i <;> rfl

theorem relative_bit (t w : Fin 4 → Bool) (i : Fin 4) :
    relative t w i = true ↔ w i ≠ t i := by
  change xor (t i) (w i) = true ↔ _
  cases t i <;> cases w i <;> decide

theorem fixed_target (r : Fin 5) (t : Digits) (y : Letter) (p : Miss → Bool → ℚ)
    (b : Fin 4 → Bool) :
    (y.mult : ℚ) * (∑ w, priceRun p
      (lookupRun r.val t y.digits (firstDiff r.val 4 0 (relative b w)))) =
      ((branch r.val t y).map (fun x => (x.mult : ℚ) * priceRun p x)).sum := by
  rw [← branch_sum]
  exact congrArg ((y.mult : ℚ) * ·) (Equiv.sum_comp (relative b)
    (fun w => priceRun p (lookupRun r.val t y.digits (firstDiff r.val 4 0 w))))

theorem actual_diff (C B : ℕ → Prop) (r : ℕ) (hr : r ≤ 4) (start : C r)
    (before : ∀ i, i < r → ¬ C i)
    (single : ∀ i, r ≤ i → i < 4 → C (i+1) → C i)
    (step : ∀ i, C i → (B i ↔ C (i+1))) (t y : Digits) (w : Fin 4 → Bool)
    (hw : ∀ i, w i = true ↔ ¬ B i.val) :
    let x := lookupRun r t y (firstDiff r 4 0 w)
    x.miss = misses (fun i => C i.val) (fun i => B i.val) t y ∧
      (x.carry = true ↔ C 4) := by
  obtain ⟨d,rd,hd,live,same⟩ := classify C B r hr start before single step
  have hdif : firstDiff r 4 0 w = d := by
    refine diff_spec _ _ _ _ _ (by omega) (by omega) rd ?_
    intro i l h
    have hc : C i.val := (live _ (by omega)).mpr (by omega)
    rw [hw,same _ i.isLt hc]
    omega
  dsimp only
  rw [hdif,lookupRun]
  split
  · next e =>
    refine ⟨(stops_eq _ _ _ _ r ⟨d,e⟩ (fun a => live a.val (by omega))
      (fun a => same a.val a.isLt)).symm,?_⟩
    simp [stops,live 4 le_rfl,show ¬ 4 ≤ d by omega]
  · next e =>
    refine ⟨(stays_eq _ _ _ _ r (fun i => by rw [live _ (by omega)]; omega)
        (fun i hi => (same i.val i.isLt hi).mpr (by omega))).symm,?_⟩
    simp [stays,live 4 le_rfl,hr,show 4 ≤ d by omega]

end Rank

#print axioms Rank.fixed_target
#print axioms Rank.actual_diff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
