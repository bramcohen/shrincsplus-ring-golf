import Uniform2752ReusePrefixFee

/-! Built in isolation before landing. Child repair with nonzero tangent offsets
(docs/reduction/ChildRepairOffsets.md, CHECKLIST 1.3a).  The offset `k : ℕ → ℕ` and the per-line
overhead `d : ℕ → ℕ` are PARAMETERS (no tables).  `Line.check`, `approved`, `linear` of the private
tree are not on main, so the statements below are new definitions; each has a lemma showing that
`k = 0` / constant `d` recovers the statement on main. -/
section
namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-! (1) indexed line check -/

/-- The line `l` bounds `c` at every grid point `2 ≤ i ≤ 2C`, with the offset `k i` taken off the pair
count: `c i ≤ l.f S (pairs i - m * k i)`. -/
def LineOK (S : ℕ) (l : Uniform2752.Reuse.Line) (k : ℕ → ℕ) (m C : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ i, 2 ≤ i → i ≤ C + C →
    c i ≤ Uniform2752.Reuse.Line.f S l ((pairs i : ℝ) - (m : ℝ) * (k i : ℝ))

/-- `k = 0` is the `major` hypothesis of `envelope`.  Proof by simp: safe. -/
theorem lineOK_zero (S : ℕ) (l : Uniform2752.Reuse.Line) (m C : ℕ) (c : ℕ → ℝ) :
    LineOK S l (fun _ => 0) m C c ↔
      ∀ i, 2 ≤ i → i ≤ C + C → c i ≤ Uniform2752.Reuse.Line.f S l (pairs i) := by
  simp [LineOK]

/-! (2) envelope for an arbitrary offset -/

/-- The overhead sum with offsets: `Σ_{s < 2C} excess m ((s+1)/2) (b + k (s+1))`. -/
def workloadK (C m b : ℕ) (k : ℕ → ℕ) : ℝ :=
  ∑ s ∈ range (C + C), Uniform2752.Reuse.excess m ((s + 1) / 2) (b + k (s + 1))

theorem workloadK_zero (C m b : ℕ) :
    workloadK C m b (fun _ => 0) = Uniform2752.Reuse.workload C m b := by
  simp [workloadK, Uniform2752.Reuse.workload]

/-- `envelope` for arbitrary `k` (with `k = 0` at the non-grid points `0, 1`), from `tangent`. -/
theorem envelopeK {C m T b : ℕ} (S : ℕ) (hS : 0 < S) (hc : 0 < C) (ht : 0 < T) [NeZero m]
    (l : Uniform2752.Reuse.Line) (pos : 0 < l.scale) (k : ℕ → ℕ) (k0 : ∀ i, i < 2 → k i = 0)
    (c : ℕ → ℝ) (major : LineOK S l k m C c) :
    (𝔼 h : Tape C (Fin m), c (reach h T)) ≤
    Uniform2752.Reuse.Line.f S l ((m : ℝ) * (((T - 1 + b : ℕ) : ℝ) + workloadK C m b k)) := by
  let g := fun i => if 2 ≤ i then c i else 0
  have sp : (0 : ℝ) < S := by exact_mod_cast hS
  have bound (i : ℕ) (hi : i ≤ C + C) :
      g i ≤ Uniform2752.Reuse.Line.f S l ((pairs i : ℝ) - (m : ℝ) * (k i : ℝ)) := by
    unfold g
    split
    · exact major _ (by assumption) hi
    · rename_i h2
      rw [k0 i (by omega)]
      unfold Uniform2752.Reuse.Line.f
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      positivity
  have e (h : Tape C (Fin m)) : c (reach h T) = g (reach h T) :=
    (if_pos (atleastTwo hc ht h)).symm
  simp_rw [e]
  unfold Uniform2752.Reuse.Line.f workloadK
  have hp : 0 < (l.scale : ℝ) := by exact_mod_cast pos
  refine tangent _ _ _ (by positivity) (by positivity) g same left right ht
    k (fun _ => by simp [left, right]) ?_ ?_
    (fun i => excess m ((i + 1) / 2) (b + k (i + 1))) ?_
  · intro i hi; simpa [Uniform2752.Reuse.Line.f] using bound i hi
  · intro i hi
    simpa only [Fintype.card_fin, reach, arrival] using fairCell (R := Fin m) T i hi
  · intro i hi
    simpa only [Fintype.card_fin, arrival] using (excessAt (R := Fin m) i hi (b + k (i + 1))).le

/-- `k = 0` recovers the statement of `Uniform2752.Reuse.envelope` (main). -/
theorem envelope_of_envelopeK {C m T b : ℕ} (S : ℕ) (hS : 0 < S) (hc : 0 < C) (ht : 0 < T)
    [NeZero m] (l : Uniform2752.Reuse.Line) (pos : 0 < l.scale) (c : ℕ → ℝ)
    (major : ∀ i, 2 ≤ i → i ≤ C + C → c i ≤ Uniform2752.Reuse.Line.f S l (pairs i)) :
    (𝔼 h : Tape C (Fin m), c (reach h T)) ≤
    Uniform2752.Reuse.Line.f S l
      ((m : ℝ) * (((T - 1 + b : ℕ) : ℝ) + Uniform2752.Reuse.workload C m b)) := by
  have := envelopeK (C := C) (m := m) (T := T) (b := b) S hS hc ht l pos (fun _ => 0)
    (fun _ _ => rfl) c ((lineOK_zero S l m C c).mpr major)
  rwa [workloadK_zero] at this

/-! (3) rows with a line-specific overhead `d ix` -/

/-- `Line.paid` with an arbitrary real workload `w` (so it applies to `workloadK`). -/
theorem Line.paidK {S : ℕ} (hS : 0 < S) {l : Uniform2752.Reuse.Line} (pos : 0 < l.scale)
    {m T b overhead out : ℕ} {w : ℝ}
    (e : ((T - 1 + b : ℕ) : ℝ) + w ≤ T + (overhead : ℝ) / S)
    (h : Uniform2752.Reuse.Line.bill S l m T overhead out = true) :
    Uniform2752.Reuse.Line.f S l ((m : ℝ) * (((T - 1 + b : ℕ) : ℝ) + w)) ≤ (out : ℝ) / S := by
  have sp : (0 : ℝ) < S := by exact_mod_cast hS
  have hp : 0 < (l.scale : ℝ) := by exact_mod_cast pos
  have r : l.intercept * S + l.slope * m * (T * S + overhead) ≤ out * l.scale * S :=
    Nat.le_of_ble_eq_true h
  have real : (l.intercept : ℝ) * S + l.slope * m * ((T : ℝ) * S + overhead) ≤
      (out : ℝ) * l.scale * S := by exact_mod_cast r
  unfold Uniform2752.Reuse.Line.f
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)) (by positivity))).trans ?_
  field_simp
  linarith only [real]

/-- `rowsOK` with the overhead `d r.ix` of the row's own line. -/
def rowsOKd (S : ℕ) (ls : List Uniform2752.Reuse.Line) (m : ℕ) (d : ℕ → ℕ)
    (extra n p y : ℕ) : List Uniform2752.Reuse.PrefixRow → Bool
  | [] => p == n
  | r :: rs => decide (p < r.last ∧ y ≤ r.amount ∧ extra ≤ r.amount ∧
        r.amount ≤ amountCap ∧ r.ix < ls.length) &&
      Uniform2752.Reuse.Line.bill S (pick ls r.ix) m r.last (d r.ix) (r.amount - extra) &&
      rowsOKd S ls m d extra n r.last r.amount rs

/-- Constant overhead recovers `rowsOK` (main).  Induction, simp only; not machine-checked. -/
theorem rowsOKd_const (S : ℕ) (ls : List Uniform2752.Reuse.Line) (m d extra n : ℕ) :
    ∀ (rs : List Uniform2752.Reuse.PrefixRow) (p y : ℕ),
      rowsOKd S ls m (fun _ => d) extra n p y rs = rowsOK S ls m d extra n p y rs := by
  intro rs
  induction rs with
  | nil => intro p y; rfl
  | cons r rs ih => intro p y; simp only [rowsOKd, rowsOK, ih]

def ChargeD (S : ℕ) (ls : List Uniform2752.Reuse.Line) (m : ℕ) (d : ℕ → ℕ)
    (extra t y : ℕ) : Prop :=
  extra ≤ y ∧ y ≤ amountCap ∧ ∃ i < ls.length,
    Uniform2752.Reuse.Line.bill S (pick ls i) m t (d i) (y - extra) = true

theorem chargeD_const (S : ℕ) (ls : List Uniform2752.Reuse.Line) (m d extra t y : ℕ) :
    ChargeD S ls m (fun _ => d) extra t y ↔ Charge S ls m d extra t y := Iff.rfl

theorem coverD {S : ℕ} {ls : List Uniform2752.Reuse.Line} {m : ℕ} {d : ℕ → ℕ} {extra n p y : ℕ}
    {rs : List Uniform2752.Reuse.PrefixRow}
    (ok : rowsOKd S ls m d extra n p y rs = true) :
    Covers (ChargeD S ls m d extra) p y n (expand p rs) := by
  induction rs generalizing p y with
  | nil => simp [rowsOKd] at ok; simp [Covers, expand, ok]
  | cons r rs ih =>
    rw [rowsOKd, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lt, le, hx, hy, idx⟩, bill⟩, rest⟩ := ok
    rw [expand]
    refine extend (by omega) le (by omega) ?_ (ih rest)
    intro i _ hi
    refine ⟨hx, hy, r.ix, idx, Nat.ble_eq_true_of_le ?_⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)) _) (Nat.le_of_ble_eq_true bill)

theorem sheetD {S : ℕ} {ls : List Uniform2752.Reuse.Line} {m : ℕ} {d : ℕ → ℕ} {extra n : ℕ}
    {rs : List Uniform2752.Reuse.PrefixRow}
    (ok : rowsOKd S ls m d extra n 0 S rs = true) :
    Mon (S :: expand 0 rs) ∧ ∀ j, 0 < j → j ≤ n →
      ChargeD S ls m d extra j ((S :: expand 0 rs).getD j 0) := by
  obtain ⟨len, h⟩ := coverD ok
  constructor
  · intro i hi
    rw [List.length_cons] at hi
    exact (h i (by omega)).1
  · rintro (_ | i) ht hi
    · omega
    · simpa only [Nat.zero_add, List.getD_cons_succ] using (h i (by omega)).2

/-! (4) `linear` from (1)-(3) -/

/-- Per-line overhead hypothesis (the exact-rational check of ChildRepairOffsets.md,
`H ≥ S·((b-1) + Σ excess(m,(i+1)/2,b+k(i+1)))`, in the form `paidK` consumes). -/
def OverheadOK (S : ℕ) (C m b : ℕ) (k : ℕ → ℕ) (H : ℕ) : Prop :=
  ∀ T : ℕ, 0 < T → ((T - 1 + b : ℕ) : ℝ) + workloadK C m b k ≤ T + (H : ℝ) / S

/-- Every grid point of the checked sheet is paid by one of its lines, for arbitrary offsets and
line-specific overheads. -/
theorem linear {C m b : ℕ} [NeZero m] (S : ℕ) (hS : 0 < S) (hc : 0 < C)
    (ls : List Uniform2752.Reuse.Line) (k : ℕ → ℕ) (k0 : ∀ i, i < 2 → k i = 0)
    (c : ℕ → ℝ) (d : ℕ → ℕ) (extra n : ℕ) (rs : List Uniform2752.Reuse.PrefixRow)
    (pos : ∀ i < ls.length, 0 < (pick ls i).scale)
    (line : ∀ i < ls.length, LineOK S (pick ls i) k m C c)
    (overOK : ∀ i < ls.length, OverheadOK S C m b k (d i))
    (ok : rowsOKd S ls m d extra n 0 S rs = true) :
    ∀ j, 0 < j → j ≤ n → ∃ i < ls.length,
      (𝔼 h : Tape C (Fin m), c (reach h j)) ≤
        (((S :: expand 0 rs).getD j 0 - extra : ℕ) : ℝ) / S := by
  intro j hj hjn
  obtain ⟨_, _, i, hi, bill⟩ := (sheetD ok).2 j hj hjn
  refine ⟨i, hi, ?_⟩
  exact (envelopeK (C := C) (m := m) (T := j) (b := b) S hS hc hj (pick ls i) (pos i hi) k k0 c
    (line i hi)).trans (Line.paidK hS (pos i hi) (overOK i hi j hj) bill)

/-- Constant `d` and `k = 0`: the hypotheses of the shared-overhead statement of main. -/
theorem linear_zero {C m b : ℕ} [NeZero m] (S : ℕ) (hS : 0 < S) (hc : 0 < C)
    (ls : List Uniform2752.Reuse.Line) (c : ℕ → ℝ) (d extra n : ℕ)
    (rs : List Uniform2752.Reuse.PrefixRow)
    (pos : ∀ i < ls.length, 0 < (pick ls i).scale)
    (line : ∀ i < ls.length, ∀ s, 2 ≤ s → s ≤ C + C →
      c s ≤ Uniform2752.Reuse.Line.f S (pick ls i) (pairs s))
    (ok : rowsOK S ls m d extra n 0 S rs = true) (fit : fits S m C b d = true) :
    ∀ j, 0 < j → j ≤ n → ∃ i < ls.length,
      (𝔼 h : Tape C (Fin m), c (reach h j)) ≤
        (((S :: expand 0 rs).getD j 0 - extra : ℕ) : ℝ) / S := by
  refine linear (b := b) S hS hc ls (fun _ => 0) (fun _ _ => rfl) c (fun _ => d) extra n rs pos
    (fun i hi => (lineOK_zero S _ m C c).mpr (line i hi)) ?_ ((rowsOKd_const S ls m d extra n rs 0 S).trans ok)
  intro i hi T hT
  rw [workloadK_zero]
  exact overhead_ok (m := m) (hm := Nat.pos_of_ne_zero (NeZero.ne m)) (hS := hS) (ok := fit) (ht := hT)

#print axioms lineOK_zero
#print axioms envelopeK
#print axioms envelope_of_envelopeK
#print axioms Line.paidK
#print axioms rowsOKd_const
#print axioms sheetD
#print axioms linear
#print axioms linear_zero
end
end Uniform2752.Reuse
end
