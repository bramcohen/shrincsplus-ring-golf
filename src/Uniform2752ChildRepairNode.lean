import Uniform2752ChildRepairCheck
import Uniform2752FitsOffsets
import Uniform2752SaltQuote

/-!
Statement and proofs; built by the lead before landing.

Child repair (docs/reduction/ChildRepairOffsets.md, CHECKLIST 1.3a): the node lemma for a linear
join of the 2,752 lower trees with a tangent offset and a per-line overhead. Parametric: no tables.

* `ordinate A i = A_i / S` and `Table z wt s A := Tb A ∧ Salt.Levels z wt s (ordinate A)`: the
  2,752 form of the private `Ordinary.Table` (`Uniform2752.Trees.Shape`, `Uniform2752.Salt.Levels`).
* `stepEq`: `Salt.step z m C (ordinate A) (ordinate B) t` is the mean of `cost z A B (reach h t)`
  over `Tape C (Fin m)` (`m > 0`).
* `linearK`: from the child tables `A`, `B` (cap `C`), an offset `k` (`k 0 = k 1 = 0`), per-line
  overheads `d i` passing `fitsK S m C b k (d i)`, every line passing `approvedOff` on the child grid
  `grid Nat.mul zn C A B`, and `rowsOKd S ls m d extra n 0 S rs`, the parent table
  `S :: expand 0 rs` is a `Table` of `join m C n l r`.
* `linearZero`: the same at `k = 0` with one shared overhead `d` (`fits`, `rowsOK` of main): the
  private `Ordinary.linear` on main.
`S` is `Alias29.SearchCost.S`. Namespace `Uniform2752.ChildRepair`.
-/
set_option autoImplicit false

namespace Uniform2752.ChildRepair
open Uniform2752.Reuse
open Alias29.SearchCost (Tb cost grid)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-- `A_i / S`. -/
def ordinate (A : List ℕ) (i : ℕ) : ℝ := (A.getD i 0 : ℝ) / Alias29.SearchCost.S

/-- A child table: monotone, `A_0 = S`, and the `Levels` bound of the shape by `A / S`. -/
def Table (z : ℝ) (wt : ℕ) (s : Uniform2752.Trees.Shape) (A : List ℕ) : Prop :=
  Tb A ∧ Uniform2752.Salt.Levels z wt s (ordinate A)

theorem stepEq {z : ℝ} {m C : ℕ} [NeZero m] (A B : List ℕ) (t : ℕ) :
    Uniform2752.Salt.step z m C (ordinate A) (ordinate B) t =
      𝔼 h : Tape C (Fin m), cost z A B (reach h t) := by
  cases m with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ => rfl

theorem reach_zero {C m : ℕ} [NeZero m] (u : Tape C (Fin m)) : reach u 0 = 0 := by
  apply Nat.eq_zero_of_not_pos
  unfold reach
  rw [lt_tauH]
  simp

/-- The linear node with offset `k` and per-line overhead `d`. -/
theorem linearK {z : ℝ} {zn wt C n m b extra : ℕ} {l r : Uniform2752.Trees.Shape}
    {A B : List ℕ} {ls : List Line} {rs : List PrefixRow}
    (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (k : ℕ → ℕ) (k0 : ∀ i, i < 2 → k i = 0) (d : ℕ → ℕ)
    (fit : ∀ i < ls.length, fitsK Alias29.SearchCost.S m C b k (d i) = true)
    (app : approvedOff m k (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOKd Alias29.SearchCost.S ls m d extra n 0 Alias29.SearchCost.S rs = true) :
    Table z wt (.join m C n l r) (Alias29.SearchCost.S :: expand 0 rs) := by
  have hS : 0 < Alias29.SearchCost.S := by norm_num [Alias29.SearchCost.S]
  have sp := Alias29.SearchCost.S_pos
  obtain ⟨mon, _⟩ := sheetD rows
  refine ⟨⟨mon, rfl⟩, .join a.2 c.2 ?_⟩
  intro j hj
  letI : NeZero m := ⟨hm.ne'⟩
  rw [stepEq]
  rcases Nat.eq_zero_or_pos j with e | ht
  · subst j
    have e : ∀ u : Tape C (Fin m), cost z A B (reach u 0) = 1 := by
      intro u
      rw [reach_zero]
      unfold cost
      rw [show (0 + 1) / 2 = 0 from rfl, a.1.2, c.1.2, div_self sp.ne', pow_zero]
      ring
    simp_rw [e]
    simp [ordinate, sp.ne']
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have ok := approvedOff_sound hz0 hn hc ha hb app
  obtain ⟨i, _, h⟩ := Uniform2752.Reuse.linear (b := b) Alias29.SearchCost.S hS hc ls k k0 (cost z A B) d extra n rs
    (fun i hi => (ok i hi).1) (fun i hi => (ok i hi).2)
    (fun i hi => fitsK_sound hm hS (fit i hi)) rows j ht hj
  refine h.trans ?_
  unfold ordinate
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) sp.le

/-- Offset `0` and one shared overhead `d`: the hypotheses of the present `fits` and `rowsOK`. -/
theorem linearZero {z : ℝ} {zn wt C n m b d extra : ℕ} {l r : Uniform2752.Trees.Shape}
    {A B : List ℕ} {ls : List Line} {rs : List PrefixRow}
    (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (fit : fits Alias29.SearchCost.S m C b d = true)
    (app : approvedOff m (fun _ => 0) (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOK Alias29.SearchCost.S ls m d extra n 0 Alias29.SearchCost.S rs = true) :
    Table z wt (.join m C n l r) (Alias29.SearchCost.S :: expand 0 rs) := by
  have hS : 0 < Alias29.SearchCost.S := by norm_num [Alias29.SearchCost.S]
  refine linearK (b := b) (extra := extra) hz hn a c hc ha hb hm (fun _ => 0) (fun _ _ => rfl) (fun _ => d)
    (fun _ _ => fitsK_zero hm hS fit) app ?_
  rw [rowsOKd_const]
  exact rows

#print axioms stepEq
#print axioms reach_zero
#print axioms linearK
#print axioms linearZero

end
end Uniform2752.ChildRepair
