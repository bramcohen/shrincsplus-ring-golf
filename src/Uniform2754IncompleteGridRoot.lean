import Uniform2754IncompleteGridCalc
import Uniform2754IncompleteTerminalRound
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows (Roots lowerNode upperNode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

def amount (p : Price) : ℚ≥0 := (p.1 : ℚ≥0) / p.2

theorem size_pos (n a b : ℕ) : 0 < size n a b := by
  unfold size
  split_ifs <;> decide

theorem root_pos (n a b : ℕ) : 0 < (root n a b).2 := size_pos _ _ _

theorem size_eq (n a b : ℕ) (hb : 0 < b) :
    Terminal.tier n ((a : ℚ≥0) / b) = size n a b := by
  simp only [Terminal.tier,size,div_le_iff₀ (by positivity : (0:ℚ≥0) < b),one_mul,Nat.cast_le]

theorem root_eq (n a b : ℕ) (hn : 0 < n) (hb : 0 < b) (v : valid n a b = true) :
    Terminal.grid.up n ((a : ℚ≥0)/b) = amount (root n a b) := by
  let p := root n a b
  let x := (a : ℚ≥0)/b
  have hs : 0 < (p.2 : ℚ≥0) := by exact_mod_cast root_pos n a b
  have eq : Terminal.tier n x = p.2 := size_eq n a b hb
  have test (i : ℕ) : x ≤ ((i : ℚ≥0)/p.2)^n ↔ a*p.2^n ≤ i^n*b := by
    unfold x
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  have pair : (p.1-1)^n*b < a*p.2^n ∧ a*p.2^n ≤ p.1^n*b := of_decide_eq_true v
  apply le_antisymm
  · change (IncompleteRows.RootGrid.roots (Terminal.tier n x) (Terminal.tierPos n x)).up n x ≤
      (p.1 : ℚ≥0)/p.2
    have up := IncompleteRows.RootGrid.upper (Terminal.tier n x) (Terminal.tierPos n x)
      (i:=p.1) (x:=x) hn (by rw [eq]; exact (test _).mpr pair.2)
    exact up.trans (by rw [eq])
  obtain ⟨i,hi⟩ : ∃ i : ℕ, Terminal.grid.up n x = (i : ℚ≥0)/p.2 := by
    rw [←eq]
    simp only [Terminal.grid,IncompleteRows.RootGrid.roots,dif_pos hn]
    exact ⟨_,rfl⟩
  have bound := Terminal.grid.sound n x hn
  rw [hi] at bound
  have le : p.1 ≤ i := by
    by_contra! h
    have step : i^n*b ≤ (p.1-1)^n*b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    exact (not_lt_of_ge ((test i).mp bound)) (lt_of_le_of_lt step pair.1)
  change (p.1 : ℚ≥0)/p.2 ≤ Terminal.grid.up n x
  rw [hi]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) hs.le

#print axioms root_eq
end
end Uniform2754.GridCalc
