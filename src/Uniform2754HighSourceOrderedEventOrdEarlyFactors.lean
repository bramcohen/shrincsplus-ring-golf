import Uniform2754HighSourceOrderedEventOrdEarlyScale
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! Group the normalized input factors in any convenient order before
proving a pointwise price inequality. -/
namespace Uniform2754.EarlyReplay
noncomputable section
open Table

def normalized (s : ℕ) (u : Env) (l : List Table) : ℝ :=
  (l.map fun f => (read u f : ℝ) / s).prod

theorem normalized_append (s : ℕ) (u : Env) (l r : List Table) :
    normalized s u (l ++ r) = normalized s u l * normalized s u r := by
  simp [normalized]

theorem normalized_perm (s : ℕ) (u : Env) {l r : List Table} (h : List.Perm l r) :
    normalized s u l = normalized s u r :=
  (h.map _).prod_eq

namespace Expr

def factors : Expr → List Table
  | input f => [f]
  | join a b => factors a ++ factors b
  | total _ _ a => factors a

theorem normalized_flat (a : Expr) (s : ℕ) (u : Env) :
    normalized s u a.factors = (a.flat u : ℝ) / (s : ℝ) ^ (a.degree + 1) := by
  induction a with
  | input f => simp [normalized,factors,flat,leaves,weight,exactValue,degree]
  | total i t a ih => exact ih
  | join a b ha hb =>
    rw [factors,normalized_append,ha,hb,div_mul_div_comm,← pow_add]
    rw [show a.degree + 1 + (b.degree + 1) = (join a b).degree + 1 by rw [degree]; omega]
    simp only [flat,leaves,weight_append,Nat.cast_mul]

theorem factor_bound (a : Expr) (s : ℕ) (u : Env) (hs : 0 < s) (w : ℝ)
    (l : List Table) (hp : a.factors.Perm l) (hw : w ≤ normalized s u l) :
    w * (s : ℝ) ^ (a.degree + 1) ≤ a.flat u := by
  rw [← normalized_perm s u hp,normalized_flat] at hw
  exact (le_div_iff₀ (by positivity)).mp hw

#print axioms factor_bound
end Expr
end
end Uniform2754.EarlyReplay
