import ReaderGrid2752

/-! R10 live fees, the generic parts of ReaderPath2752 §3.

* `fibre_hits`: one varied coordinate.  Write the draw as `C × V` through `e`.  If the test
  does not depend on the varied value, and on a tested context at most `rate · |V|` values
  hit, then the expected number of tested hits is at most `rate` times the expected number
  of tests.
* `union_hits`: an event covered by tested hits at finitely many locations, each priced by
  `fibre_hits` (possibly through a different partition of the draw), costs at most the sum
  of the live fees `Σ_l rate_l · 1[test_l]`.  This is the form of `eD`, `eM` and `eA` in
  `installedPath2752_gates`, with `H₀`, `γ · Z` and `Hu` the live fees of the deep and
  quarter, middle and upper tests.
* `LiveKind`, `charge_le_row`: the eight charged step kinds of §3 with the row of
  `actionTable2752` that pays each.  Row 1 pays γ′ (its fee is `(1 + 2^-60) · ceiling` and
  `ceiling = m / (1 - 24 m) = readerGamma`).
* `budget_of_kinds`: if every step of a run with a kind is taken with that kind's row, then
  `floorQ · J + H₀ + γ′ · Z + Hu + floorQ · D⋆ ≤ T` for the counts and fees by kind and the
  total fee `T` of the rows: the pointwise `budget` of `installedPath2752_gates`.

What remains physical: the partitions and the counts for `fibre_hits` at each family, and
the classification of the run's steps with the policy's rows.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid
  rateC rateV rateP0)
open scoped Classical
open Finset
noncomputable section

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split <;> norm_num

theorem ind_and (P Q : Prop) (hP : P) : ind (P ∧ Q) = ind Q := by
  unfold ind
  by_cases hQ : Q
  · rw [if_pos ⟨hP, hQ⟩, if_pos hQ]
  · rw [if_neg (fun h => hQ h.2), if_neg hQ]

theorem ind_and_false (P Q : Prop) (hP : ¬ P) : ind (P ∧ Q) = 0 := by
  unfold ind; rw [if_neg (fun h => hP h.1)]

/-! ## One varied coordinate -/

/-- Fibre counting: the tested hits cost at most `rate` per test. -/
theorem fibre_hits {Ω C V : Type} [Fintype Ω] [Fintype C] [Fintype V] (e : Ω ≃ C × V)
    (test hit : Ω → Prop) (rate : ℚ) (r0 : 0 ≤ rate)
    (indep : ∀ c v v', test (e.symm (c, v)) → test (e.symm (c, v')))
    (count : ∀ c v, test (e.symm (c, v)) →
      (∑ v', ind (hit (e.symm (c, v')))) ≤ rate * Fintype.card V) :
    (∑ ω, ind (test ω ∧ hit ω)) ≤ ∑ ω, rate * ind (test ω) := by
  have re : ∀ f : Ω → ℚ, (∑ ω, f ω) = ∑ c, ∑ v, f (e.symm (c, v)) := by
    intro f
    rw [Fintype.sum_equiv e f (fun x => f (e.symm x)) (fun ω => by simp), Fintype.sum_prod_type]
  rw [re (fun ω => ind (test ω ∧ hit ω)), re (fun ω => rate * ind (test ω))]
  apply Finset.sum_le_sum
  intro c _
  by_cases ht : ∃ v, test (e.symm (c, v))
  · obtain ⟨v, hv⟩ := ht
    have all : ∀ v', test (e.symm (c, v')) := fun v' => indep c v v' hv
    calc (∑ v', ind (test (e.symm (c, v')) ∧ hit (e.symm (c, v'))))
        = ∑ v', ind (hit (e.symm (c, v'))) :=
          Finset.sum_congr rfl fun v' _ => ind_and _ _ (all v')
      _ ≤ rate * Fintype.card V := count c v hv
      _ = ∑ v', rate * ind (test (e.symm (c, v'))) := by
          have one : ∀ v', ind (test (e.symm (c, v'))) = 1 := fun v' => by
            unfold ind; rw [if_pos (all v')]
          simp only [one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · push Not at ht
    have z1 : (∑ v', ind (test (e.symm (c, v')) ∧ hit (e.symm (c, v')))) = 0 :=
      Finset.sum_eq_zero fun v' _ => ind_and_false _ _ (ht v')
    have z2 : (∑ v', rate * ind (test (e.symm (c, v')))) = 0 :=
      Finset.sum_eq_zero fun v' _ => by unfold ind; rw [if_neg (ht v'), mul_zero]
    rw [z1, z2]

/-- The union over tested locations. -/
theorem union_hits {Ω L : Type} [Fintype Ω] [Fintype L] (event : Ω → Prop)
    (test hit : L → Ω → Prop) (rate : L → ℚ)
    (cover : ∀ ω, event ω → ∃ l, test l ω ∧ hit l ω)
    (per : ∀ l, (∑ ω, ind (test l ω ∧ hit l ω)) ≤ ∑ ω, rate l * ind (test l ω)) :
    (∑ ω, ind (event ω)) ≤ ∑ ω, ∑ l, rate l * ind (test l ω) := by
  have pt : ∀ ω, ind (event ω) ≤ ∑ l, ind (test l ω ∧ hit l ω) := by
    intro ω
    by_cases he : event ω
    · obtain ⟨l, hl⟩ := cover ω he
      have h1 : ind (test l ω ∧ hit l ω) = 1 := by unfold ind; rw [if_pos hl]
      calc ind (event ω) ≤ 1 := ind_le_one _
        _ = ind (test l ω ∧ hit l ω) := h1.symm
        _ ≤ ∑ l', ind (test l' ω ∧ hit l' ω) :=
          Finset.single_le_sum (f := fun l' => ind (test l' ω ∧ hit l' ω))
            (fun l' _ => ind_nonneg _) (Finset.mem_univ l)
    · rw [show ind (event ω) = 0 from by unfold ind; rw [if_neg he]]
      exact Finset.sum_nonneg fun l _ => ind_nonneg _
  calc (∑ ω, ind (event ω)) ≤ ∑ ω, ∑ l, ind (test l ω ∧ hit l ω) := Finset.sum_le_sum fun ω _ => pt ω
    _ = ∑ l, ∑ ω, ind (test l ω ∧ hit l ω) := Finset.sum_comm
    _ ≤ ∑ l, ∑ ω, rate l * ind (test l ω) := Finset.sum_le_sum fun l _ => per l
    _ = ∑ ω, ∑ l, rate l * ind (test l ω) := Finset.sum_comm


/-! ## In the triple-sum form of the gates -/

theorem sum3_eq {Ω₀ A S : Type} [Fintype Ω₀] [Fintype A] [Fintype S] (f : Ω₀ → A → S → ℚ) :
    (∑ ω, ∑ a, ∑ s, f ω a s) = ∑ x : Ω₀ × A × S, f x.1 x.2.1 x.2.2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_prod_type]

/-- `eD`, `eM`, `eA` from tested hits: the cost of an event covered by tested hits is at most
the live fees of the tests, given the fibre count of each test. -/
theorem union_hits3 {Ω₀ A S L : Type} [Fintype Ω₀] [Fintype A] [Fintype S] [Fintype L]
    (event : Ω₀ → A → S → Prop) (test hit : L → Ω₀ → A → S → Prop) (rate : L → ℚ)
    (cover : ∀ ω a s, event ω a s → ∃ l, test l ω a s ∧ hit l ω a s)
    (per : ∀ l, (∑ ω, ∑ a, ∑ s, ind (test l ω a s ∧ hit l ω a s)) ≤
      ∑ ω, ∑ a, ∑ s, rate l * ind (test l ω a s)) :
    (∑ ω, ∑ a, ∑ s, ind (event ω a s)) ≤ ∑ ω, ∑ a, ∑ s, ∑ l, rate l * ind (test l ω a s) := by
  rw [sum3_eq (fun ω a s => ind (event ω a s)), sum3_eq (fun ω a s => ∑ l, rate l * ind (test l ω a s))]
  refine union_hits (fun x : Ω₀ × A × S => event x.1 x.2.1 x.2.2)
    (fun l x => test l x.1 x.2.1 x.2.2) (fun l x => hit l x.1 x.2.1 x.2.2) rate
    (fun x hx => cover x.1 x.2.1 x.2.2 hx) fun l => ?_
  have := per l
  rw [sum3_eq (fun ω a s => ind (test l ω a s ∧ hit l ω a s)),
    sum3_eq (fun ω a s => rate l * ind (test l ω a s))] at this
  exact this

/-- `eD` (or `eA`) itself: `D0 ≤ ind event` pointwise and `H0` the live fee of the tests. -/
theorem eD_of {Ω₀ A S L : Type} [Fintype Ω₀] [Fintype A] [Fintype S] [Fintype L]
    (D0 H0 : Ω₀ → A → S → ℚ) (event : Ω₀ → A → S → Prop)
    (test hit : L → Ω₀ → A → S → Prop) (rate : L → ℚ)
    (hD : ∀ ω a s, D0 ω a s ≤ ind (event ω a s))
    (hH : ∀ ω a s, H0 ω a s = ∑ l, rate l * ind (test l ω a s))
    (cover : ∀ ω a s, event ω a s → ∃ l, test l ω a s ∧ hit l ω a s)
    (per : ∀ l, (∑ ω, ∑ a, ∑ s, ind (test l ω a s ∧ hit l ω a s)) ≤
      ∑ ω, ∑ a, ∑ s, rate l * ind (test l ω a s)) :
    (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s := by
  calc (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, ind (event ω a s) :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => hD ω a s
    _ ≤ _ := union_hits3 event test hit rate cover per
    _ = ∑ ω, ∑ a, ∑ s, H0 ω a s := by simp only [hH]

/-! ## The pointwise budget -/

/-- The charged step kinds of §3. -/
inductive LiveKind
  | seed | deep | guard | low | middle | upperI | upperS | suffix
  deriving DecidableEq

/-- The row of `actionTable2752` that pays a kind. -/
def LiveKind.row : LiveKind → Fin 14
  | .seed => 6 | .deep => 2 | .guard => 8 | .low => 7 | .middle => 1 | .upperI => 9
  | .upperS => 10 | .suffix => 6

/-- What a kind is charged in (3). -/
def LiveKind.charge : LiveKind → ℚ
  | .seed => Short2755.Windows.floorQ
  | .deep => Uniform2754.Menu.m
  | .guard => rateV
  | .low => Short2755.Windows.floorQ
  | .middle => readerGamma'
  | .upperI => rateC
  | .upperS => rateP0
  | .suffix => Short2755.Windows.floorQ

theorem charge_le_row (k : LiveKind) : k.charge ≤ (actionTable2752 k.row).fee := by
  cases k <;> decide +kernel

theorem fee_nonneg (i : Fin 14) : 0 ≤ (actionTable2752 i).fee := (actionTable2752_valid i).1

/-- The five quantities of (3) on a run of `n` steps with kinds. -/
def kindCount (kind : ℕ → Option LiveKind) (n : ℕ) (k : LiveKind) : ℚ :=
  ∑ i ∈ range n, ind (kind i = some k)

def liveJ (kind : ℕ → Option LiveKind) (n : ℕ) : ℚ := kindCount kind n .seed
def liveH0 (kind : ℕ → Option LiveKind) (n : ℕ) : ℚ :=
  Uniform2754.Menu.m * kindCount kind n .deep + rateV * kindCount kind n .guard +
    Short2755.Windows.floorQ * kindCount kind n .low
def liveZ (kind : ℕ → Option LiveKind) (n : ℕ) : ℚ := kindCount kind n .middle
def liveHu (kind : ℕ → Option LiveKind) (n : ℕ) : ℚ :=
  rateC * kindCount kind n .upperI + rateP0 * kindCount kind n .upperS
def liveStar (kind : ℕ → Option LiveKind) (n : ℕ) : ℚ := kindCount kind n .suffix

/-- The total fee of the rows taken. -/
def rowFee (row : ℕ → Fin 14) (n : ℕ) : ℚ := ∑ i ∈ range n, (actionTable2752 (row i)).fee

def stepCharge (k : Option LiveKind) : ℚ := match k with
  | some k => k.charge
  | none => 0

theorem stepCharge_split (o : Option LiveKind) :
    stepCharge o =
      Short2755.Windows.floorQ * ind (o = some .seed) +
      (Uniform2754.Menu.m * ind (o = some .deep) + rateV * ind (o = some .guard) +
        Short2755.Windows.floorQ * ind (o = some .low)) +
      readerGamma' * ind (o = some .middle) +
      (rateC * ind (o = some .upperI) + rateP0 * ind (o = some .upperS)) +
      Short2755.Windows.floorQ * ind (o = some .suffix) := by
  rcases o with _ | k
  · simp [stepCharge, ind]
  · cases k <;> simp [stepCharge, LiveKind.charge, ind]

/-- **The pointwise budget of (3)**: every step with a kind takes that kind's row. -/
theorem budget_of_kinds (kind : ℕ → Option LiveKind) (row : ℕ → Fin 14) (n : ℕ)
    (hrow : ∀ i < n, ∀ k, kind i = some k → row i = k.row) :
    Short2755.Windows.floorQ * liveJ kind n + liveH0 kind n + readerGamma' * liveZ kind n +
      liveHu kind n + Short2755.Windows.floorQ * liveStar kind n ≤ rowFee row n := by
  have e : Short2755.Windows.floorQ * liveJ kind n + liveH0 kind n + readerGamma' * liveZ kind n +
      liveHu kind n + Short2755.Windows.floorQ * liveStar kind n =
      ∑ i ∈ range n, stepCharge (kind i) := by
    simp only [liveJ, liveH0, liveZ, liveHu, liveStar, kindCount, Finset.mul_sum, stepCharge_split,
      Finset.sum_add_distrib]
  rw [e]
  unfold rowFee
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  cases hk : kind i with
  | none => simp only [stepCharge]; exact fee_nonneg _
  | some k =>
    simp only [stepCharge]
    rw [hrow i hi' k hk]
    exact charge_le_row k

#print axioms fibre_hits
#print axioms union_hits
#print axioms union_hits3
#print axioms eD_of
#print axioms charge_le_row
#print axioms budget_of_kinds

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
