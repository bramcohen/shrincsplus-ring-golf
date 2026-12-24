import Uniform2754ChainServiceNewLines
set_option autoImplicit false

/-! Offset versions of `Line.check`, `Line.majorant`, `envelope` and `Line.paid`. The offset function
`k : ℕ → ℕ` is the one `tangent` already takes: the line is required against `pairs i - m * k i`,
and the overhead sum uses `b + k (s+1)`. With `k = fun _ => 0` these are the old statements
(`checkOff_zero`). `rowsOK` and `Line.bill` need no change: the overhead `d` of a node is a
parameter there, and the node's offsets enter only through `workloadOff` in `paidOff`. -/
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
open Alias29.SearchCost (S S_pos Pl Sq Ky grid grid_ok cost)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-- The line check at the offset `k`: each point (index `t`, key `p`, bound `g`) must satisfy
`g * scale + m * k t * slope ≤ intercept + p * slope`. `t` is the index of the first point. -/
def Line.checkOff (l : Line) (m : ℕ) (k : ℕ → ℕ) : ℕ → Pl → Bool
  | _, .nil => true
  | t, .cons p g r =>
      Nat.ble (g * l.scale + m * k t * l.slope) (l.intercept + p * l.slope) &&
        l.checkOff m k (t + 1) r

theorem Line.checkOff_nil (l : Line) (m : ℕ) (k : ℕ → ℕ) (t : ℕ) :
    l.checkOff m k t .nil = true := rfl

/-- The overhead sum with the offsets: `workload` is the case `k = 0`. -/
def workloadOff (C m b : ℕ) (k : ℕ → ℕ) : ℝ :=
  ∑ s ∈ range (C + C), excess m ((s + 1) / 2) (b + k (s + 1))

theorem workloadOff_zero (C m b : ℕ) : workloadOff C m b (fun _ => 0) = workload C m b := by
  unfold workloadOff workload
  simp

theorem Line.majorantOff (l : Line) (pos : 0 < l.scale) (m : ℕ) (k : ℕ → ℕ) {E : ℕ} {g : ℕ → ℝ}
    {q : Pl} {n : ℕ} (sq : Sq Nat.mul E g n q) (test : l.checkOff m k n q = true) :
    ∀ i, n ≤ i → i ≤ E → g i ≤ l.f (((pairs i : ℕ) : ℝ) - m * k i) := by
  induction q generalizing n with
  | nil => rw [Sq] at sq; intro i a b; omega
  | cons p y t ih =>
    rw [Sq] at sq
    rw [Line.checkOff, Bool.and_eq_true] at test
    intro i a b
    rcases a.eq_or_lt with eq | lt
    · subst i
      have ep : p = pairs n := sq.2.1
      have r : y * l.scale + m * k n * l.slope ≤ l.intercept + p * l.slope :=
        Nat.le_of_ble_eq_true test.1
      have er : (y : ℝ) * l.scale + m * k n * l.slope ≤ (l.intercept : ℝ) + p * l.slope := by
        exact_mod_cast r
      have sp := S_pos
      have hp : 0 < (l.scale : ℝ) := by positivity
      have ep' : (p : ℝ) = ((pairs n : ℕ) : ℝ) := by exact_mod_cast ep
      have h1 := mul_le_mul_of_nonneg_right sq.2.2.1 hp.le
      unfold Line.f
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
      rw [ep'] at er
      nlinarith [h1, er]
    · exact ih sq.2.2.2 test.2 i lt b

theorem envelopeOff {C m T b : ℕ} (hc : 0 < C) (ht : 0 < T) [NeZero m] (k : ℕ → ℕ)
    (l : Line) (pos : 0 < l.scale) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn)
    {A B : List ℕ} (ha : C < A.length) (hb : C < B.length)
    (low : ∀ i < 2, m * k i * l.slope ≤ l.intercept)
    (ok : l.checkOff m k 2 (grid Nat.mul zn C A B) = true) :
    (𝔼 h : Tape C (Fin m), cost z A B (reach h T)) ≤
    l.f ((m : ℝ) * (((T - 1 + b : ℕ) : ℝ) + workloadOff C m b k)) := by
  let g := fun i => if 2 ≤ i then cost z A B i else 0
  have sp := S_pos
  have a := l.majorantOff pos m k (grid_ok Nat.mul hz hzn hc ha hb) ok
  have bound (i : ℕ) (hi : i ≤ C + C) : g i ≤ l.f (((pairs i : ℕ) : ℝ) - m * k i) := by
    unfold g
    by_cases h2 : 2 ≤ i
    · rw [if_pos h2]; exact a _ h2 (by omega)
    · rw [if_neg h2]
      have hz0 : ((pairs i : ℕ) : ℝ) = 0 := by
        have : i < 2 := by omega
        interval_cases i <;> simp [pairs]
      have lo : (m : ℝ) * k i * l.slope ≤ l.intercept := by exact_mod_cast low i (by omega)
      have hpos : 0 < (S : ℝ) * l.scale := by positivity
      unfold Line.f
      rw [hz0, div_mul_eq_mul_div, ← add_div]
      refine div_nonneg ?_ hpos.le
      nlinarith [lo]
  have e (h : Tape C (Fin m)) : cost z A B (reach h T) = g (reach h T) :=
    (if_pos (atleastTwo hc ht h)).symm
  simp_rw [e]
  unfold Line.f workloadOff
  refine tangent _ _ _ (by positivity) (by positivity) g same left right ht
    k (fun _ => by simp [left, right]) ?_ ?_
    (fun i => excess m ((i + 1) / 2) (b + k (i + 1))) ?_
  · intro i hi; simpa [Line.f] using bound i hi
  · intro i hi
    simpa only [Fintype.card_fin, reach, arrival] using fairCell (R := Fin m) T i hi
  · intro i hi
    simpa only [Fintype.card_fin, arrival] using (excessAt (R := Fin m) i hi (b + k (i + 1))).le

theorem Line.paidOff {l : Line} (pos : 0 < l.scale) {C m T b overhead out : ℕ} (k : ℕ → ℕ)
    (e : ((T - 1 + b : ℕ) : ℝ) + workloadOff C m b k ≤ T + (overhead : ℝ) / S)
    (h : l.bill m T overhead out = true) :
    l.f ((m : ℝ) * (((T - 1 + b : ℕ) : ℝ) + workloadOff C m b k)) ≤ (out : ℝ) / S := by
  have sp := S_pos
  have hp : 0 < (l.scale : ℝ) := by positivity
  have r : l.intercept * S + l.slope * m * (T * S + overhead) ≤ out * l.scale * S :=
    Nat.le_of_ble_eq_true h
  have real : (l.intercept : ℝ) * S + l.slope * m * ((T : ℝ) * S + overhead) ≤
      (out : ℝ) * l.scale * S := by exact_mod_cast r
  unfold Line.f
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)) (by positivity))).trans ?_
  field_simp
  linarith only [real]

end
end Uniform2753.Service.Fee
