import SignLogCapMoment2752

/-! Unnormalized charges on the actual finite table. See LogCapMoment2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev Level := Fin 15

/-- A common price scale for each live class, including the scan charge. -/
structure Sheet where
  value : Level → ℝ
  skip : Level → ℝ
  shared : Level → ℝ
  owner : Level → ℝ
  gain : Fin 3 → ℝ
  loss : Fin 3 → Level → ℝ
  nonneg : ∀ k, 0 ≤ gain k
  start : value 0 ≤ 20324
  step : ∀ j, skip j + shared j +
    (gain 2 * (gain 1 * (gain 0 * owner j + loss 0 j) + loss 1 j) + loss 2 j) ≤ value j

inductive Kind
  | skip | shared | fresh
  deriving DecidableEq

structure Trace (X : Type) where
  fee : ℕ → X → ℕ
  live : ℕ → X → Option Level
  kind : ℕ → X → Kind
  inner : ℕ → Level → Fin 3 → ℝ

variable {X : Type} [Fintype X] (p : Sheet) (t : Trace X)

def spent (i : ℕ) (x : X) := blockRate BUDGET_SIGN ^ t.fee i x

def quote (i : ℕ) (x : X) : ℝ :=
  spent t i x * (t.live i x).elim 1 p.value

def weight (i : ℕ) (j : Level) : ℝ :=
  𝔼 x, if t.live i x = some j then spent t i x else 0

def part (i : ℕ) (j : Level) (k : Kind) : ℝ :=
  𝔼 x, if t.live i x = some j ∧ t.kind i x = k then quote p t (i+1) x else 0

def OwnerCost : Prop :=
  ∀ i, i < 2^25 → ∀ j, t.inner i j 0 ≤ weight t i j * p.owner j

def Replay : Prop :=
  ∀ i, i < 2^25 → ∀ j, part p t i j .shared ≤ weight t i j * p.shared j

structure StageLaws : Prop where
  frozen : ∀ i, i < 2^25 → ∀ x, t.live i x = none → quote p t (i+1) x ≤ quote p t i x
  skip : ∀ i, i < 2^25 → ∀ j, part p t i j .skip ≤ weight t i j * p.skip j
  ht0 : ∀ i, i < 2^25 → ∀ j,
    t.inner i j 1 ≤ p.gain 0 * t.inner i j 0 + weight t i j * p.loss 0 j
  ht1 : ∀ i, i < 2^25 → ∀ j,
    t.inner i j 2 ≤ p.gain 1 * t.inner i j 1 + weight t i j * p.loss 1 j
  ht2 : ∀ i, i < 2^25 → ∀ j,
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j

theorem live_bound (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    {i : ℕ} (hi : i < 2^25) (j : Level) :
    part p t i j .skip + part p t i j .shared + part p t i j .fresh ≤
      weight t i j * p.value j := by
  have hw : 0 ≤ weight t i j := by
    apply Finset.expect_nonneg
    intro x _
    split
    · exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _
    · exact le_rfl
  have h0 := mul_le_mul_of_nonneg_left (owner i hi j) (p.nonneg 0)
  have h1 := mul_le_mul_of_nonneg_left ((laws.ht0 i hi j).trans
    (add_le_add_left h0 _)) (p.nonneg 1)
  have h2 := mul_le_mul_of_nonneg_left ((laws.ht1 i hi j).trans
    (add_le_add_left h1 _)) (p.nonneg 2)
  refine (add_le_add (add_le_add (laws.skip i hi j) (replay i hi j))
    ((laws.ht2 i hi j).trans (add_le_add_left h2 _))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (p.step j) hw)

#print axioms live_bound
end
end Alias29.U2752.LogCap.Price
