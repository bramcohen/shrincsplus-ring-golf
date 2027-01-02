import Mathlib.Algebra.Order.Field.Rat

/-! Finite upper certificates for affine recurrences with smaller predecessor indices. -/

namespace BellmanEnvelope2752

structure Term where
  predecessor : ℕ
  weight : ℚ

structure Choice where
  constant : ℚ
  terms : List Term

def Choice.terminal (constant : ℚ) : Choice := ⟨constant, []⟩

def Choice.carry (predecessor : ℕ) : Choice := ⟨0, [⟨predecessor, 1⟩]⟩

def termsValue (v : ℕ → ℚ) : List Term → ℚ
  | [] => 0
  | term :: rest => term.weight * v term.predecessor + termsValue v rest

def Choice.value (c : Choice) (v : ℕ → ℚ) : ℚ :=
  c.constant + termsValue v c.terms

def decode (scale : ℕ) (ticks : ℕ → ℕ) (i : ℕ) : ℚ :=
  (ticks i : ℚ) / (scale : ℚ)

private def termOK (i : ℕ) (term : Term) : Bool :=
  decide (term.predecessor < i ∧ 0 ≤ term.weight)

def checkChoice (scale : ℕ) (ticks : ℕ → ℕ) (i : ℕ) (c : Choice) : Bool :=
  (decide (0 ≤ c.constant) && c.terms.all (termOK i)) &&
    decide (c.value (decode scale ticks) ≤ decode scale ticks i)

def checkRow (scale : ℕ) (ticks : ℕ → ℕ) (i : ℕ) (choices : List Choice) : Bool :=
  choices.all (checkChoice scale ticks i)

def check (n scale : ℕ) (ticks : ℕ → ℕ) (choices : ℕ → List Choice) : Bool :=
  decide (0 < scale) && (List.range n).all (fun i => checkRow scale ticks i (choices i))

/-- One-step coverage supplied by the original recurrence. -/
def Covers (n : ℕ) (choices : ℕ → List Choice) (v : ℕ → ℚ) : Prop :=
  ∀ i < n, v i ≤ 0 ∨ ∃ c ∈ choices i, v i ≤ c.value v

theorem decode_nonneg (scale : ℕ) (ticks : ℕ → ℕ) (i : ℕ) :
    0 ≤ decode scale ticks i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A scaled comparison justifies an outward rounding of a price. -/
theorem le_decode_of_scaled_le {scale : ℕ} (positive : 0 < scale)
    {ticks : ℕ → ℕ} {i : ℕ} {price : ℚ} (round : price * scale ≤ (ticks i : ℚ)) :
    price ≤ decode scale ticks i :=
  (le_div_iff₀ (Nat.cast_pos.mpr positive)).mpr round

private theorem termsValue_mono {v u : ℕ → ℚ} {terms : List Term}
    (bounds : ∀ term ∈ terms, 0 ≤ term.weight ∧ v term.predecessor ≤ u term.predecessor) :
    termsValue v terms ≤ termsValue u terms := by
  induction terms with
  | nil => exact le_rfl
  | cons term rest ih =>
    obtain ⟨weight, order⟩ := bounds term (by simp)
    exact add_le_add (mul_le_mul_of_nonneg_left order weight)
      (ih (fun t member => bounds t (List.mem_cons_of_mem _ member)))

theorem checkChoice_sound {scale i : ℕ} {ticks : ℕ → ℕ} {c : Choice}
    (ok : checkChoice scale ticks i c = true) :
    (∀ term ∈ c.terms, term.predecessor < i ∧ 0 ≤ term.weight) ∧
      c.value (decode scale ticks) ≤ decode scale ticks i := by
  simp only [checkChoice, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨?_, ok.2⟩
  intro term member
  have h := List.all_eq_true.mp ok.1.2 term member
  simpa only [termOK, decide_eq_true_eq] using h

theorem checkRow_choice {scale i : ℕ} {ticks : ℕ → ℕ} {choices : List Choice}
    (row : checkRow scale ticks i choices = true) {c : Choice} (member : c ∈ choices) :
    (∀ term ∈ c.terms, term.predecessor < i ∧ 0 ≤ term.weight) ∧
      c.value (decode scale ticks) ≤ decode scale ticks i :=
  checkChoice_sound (List.all_eq_true.mp row c member)

theorem check_row {n scale : ℕ} {ticks : ℕ → ℕ} {choices : ℕ → List Choice}
    (ok : check n scale ticks choices = true) {i : ℕ} (inside : i < n) :
    checkRow scale ticks i (choices i) = true :=
  List.all_eq_true.mp (Bool.and_eq_true.mp ok).2 i (List.mem_range.mpr inside)

/-- Checked rows imply a pointwise upper bound, including rows checked in separate batches. -/
theorem sound_rows {n scale : ℕ} {ticks : ℕ → ℕ} {choices : ℕ → List Choice} {v : ℕ → ℚ}
    (rows : ∀ i < n, checkRow scale ticks i (choices i) = true)
    (cover : Covers n choices v) : ∀ i < n, v i ≤ decode scale ticks i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro inside
    rcases cover i inside with nonpos | ⟨choice, member, bound⟩
    · exact nonpos.trans (decode_nonneg scale ticks i)
    · obtain ⟨terms, upper⟩ :=
        checkChoice_sound (List.all_eq_true.mp (rows i inside) choice member)
      refine bound.trans ((add_le_add_left (termsValue_mono ?_) choice.constant).trans upper)
      intro term termMember
      obtain ⟨earlier, weight⟩ := terms term termMember
      exact ⟨weight, ih term.predecessor earlier (earlier.trans inside)⟩

theorem sound {n scale : ℕ} {ticks : ℕ → ℕ} {choices : ℕ → List Choice} {v : ℕ → ℚ}
    (ok : check n scale ticks choices = true) (cover : Covers n choices v) :
    ∀ i < n, v i ≤ decode scale ticks i :=
  sound_rows (fun _ inside => check_row ok inside) cover

#print axioms le_decode_of_scaled_le
#print axioms checkChoice_sound
#print axioms checkRow_choice
#print axioms check_row
#print axioms sound_rows
#print axioms sound

end BellmanEnvelope2752
