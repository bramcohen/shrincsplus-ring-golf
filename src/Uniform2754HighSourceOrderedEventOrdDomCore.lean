import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Uniform2754HighSourceOrderedEventOrdCycRead
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three target states. Rows record the state before the first site,
columns the state at the most recently processed site. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev Coord := ZMod 2049
abbrev Mat := St → St → ℝ

def unit : Mat := fun i j => if i = j then 1 else 0

def tr (M : Mat) := M .E .E + M .O1 .O1 + M .O2 .O2

def off (M : Mat) (i : St) : St → ℝ
  | .E => M i .E + M i .O2
  | _ => 0

def onSite (u a : ℝ) (M : Mat) (i : St) : St → ℝ
  | .E => 0
  | .O1 => M i .E * u * a
  | .O2 => (M i .O1 + M i .O2) * a

def push (u a : ℝ) (M : Mat) : Mat := fun i j => off M i j + onSite u a M i j

theorem push_bound {u a b d : ℝ} {M N : Mat} (hu : 0 ≤ u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hn : ∀ i j, 0 ≤ N i j) (hd : 0 ≤ d) (h : ∀ i j, M i j ≤ d * N i j) (i j : St) :
    push u a M i j ≤ d * push u b N i j := by
  cases j <;> simp only [push, off, onSite, add_zero, zero_add]
  · rw [mul_add]
    exact add_le_add (h _ _) (h _ _)
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h _ _) hu) hab ha
      (mul_nonneg (mul_nonneg hd (hn _ _)) hu)
  · rw [← mul_assoc, mul_add d]
    exact mul_le_mul (add_le_add (h _ _) (h _ _)) hab ha
      (add_nonneg (mul_nonneg hd (hn _ _)) (mul_nonneg hd (hn _ _)))

def oneWord (c : Coord) (u : ℝ) (a : Coord → ℝ) (P : Finset Coord) : ℕ → Mat
  | 0 => unit
  | n+1 => if c+n ∈ P then onSite u (a (c+n)) (oneWord c u a P n)
    else off (oneWord c u a P n)

theorem word_nn {u : ℝ} {a : Coord → ℝ} (hu : 0 ≤ u) (ha : ∀ x, 0 ≤ a x)
    (c : Coord) (P : Finset Coord) (n : ℕ) (i j : St) : 0 ≤ oneWord c u a P n i j := by
  induction n generalizing j with
  | zero => simp only [oneWord, unit]; split <;> simp
  | succ n ih =>
    rw [oneWord]
    split <;> cases j <;> simp only [onSite, off] <;>
      first | exact le_rfl | exact add_nonneg (ih _) (ih _)
            | exact mul_nonneg (mul_nonneg (ih _) hu) (ha _)
            | exact mul_nonneg (add_nonneg (ih _) (ih _)) (ha _)

theorem win_right (c : Coord) (n : ℕ) : win c (n+1) = insert (c+n) (win c n) := by
  simp only [win, range_add_one, image_insert]

theorem fresh (c : Coord) {n : ℕ} (hn : n < 2049) : c + (n : Coord) ∉ win c n := by
  intro h
  obtain ⟨i, hi, he⟩ := mem_win.mp h
  have := natCast_zmod_inj (hi.trans hn) hn (add_left_cancel he)
  omega

theorem agree (c : Coord) (u : ℝ) (a : Coord → ℝ) (P Q : Finset Coord) (n : ℕ)
    (h : ∀ v ∈ win c n, v ∈ P ↔ v ∈ Q) : oneWord c u a P n = oneWord c u a Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [win_right] at h
    rw [oneWord, oneWord, ih (fun v hv => h v (mem_insert_of_mem hv))]
    simp only [h _ (mem_insert_self _ _)]

def bonus (xi : ℝ) (W P : Finset Coord) : ℝ :=
  if ∃ z ∈ P, z ∈ W then xi else 1

def total (c : Coord) (u xi : ℝ) (a : Coord → ℝ) (W : Finset Coord) (n : ℕ) : Mat :=
  fun i j => ∑ P ∈ (win c n).powerset, bonus xi W P * oneWord c u a P n i j

theorem total_step (c : Coord) (u xi : ℝ) (a : Coord → ℝ) (W : Finset Coord)
    {n : ℕ} (hn : n < 2049) (hw : c + (n : Coord) ∉ W) :
    total c u xi a W (n+1) = push u (a (c+n)) (total c u xi a W n) := by
  funext i j
  unfold total
  rw [win_right, sum_powerset_insert (fresh c hn)]
  have e0 : ∀ P ∈ (win c n).powerset, oneWord c u a P (n+1) = off (oneWord c u a P n) := by
    intro P hp
    rw [oneWord, if_neg (fun h => fresh c hn (mem_powerset.mp hp h))]
  have e1 : ∀ P : Finset Coord, oneWord c u a (insert (c+n) P) (n+1) =
      onSite u (a (c+n)) (oneWord c u a P n) := by
    intro P
    rw [oneWord, if_pos (mem_insert_self _ _), agree c u a _ P n]
    intro x hx
    exact mem_insert.trans (or_iff_right (fun he => fresh c hn (he ▸ hx)))
  have eb : ∀ P, bonus xi W (insert (c+n) P) = bonus xi W P := by
    intro P
    simp [bonus, hw]
  rw [sum_congr rfl (fun P h => congrArg (fun M : Mat => bonus xi W P * M i j) (e0 P h))]
  cases j <;> simp only [e1, eb, push, off, onSite, mul_zero, sum_const_zero, add_zero, zero_add,
    mul_add, add_mul, sum_add_distrib, sum_mul, mul_assoc]

#print axioms total_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
