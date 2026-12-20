import Uniform2754ChainWarmProofTraceShadowFlow

namespace WarmCore.Intake.Shadow

/-- Public interface for the six steps. The indices may be restricted to the
reachable states and sample slots. Only steps 0 through 5 require carry checks. -/
structure Cell where
  k : ℕ
  i : ℕ
  g : ℕ
  c : ℕ
  F : ℕ
  G : ℕ
  C : ℕ

structure Slot where
  k : ℕ
  i : ℕ
  g : ℕ
  F : ℕ
  G : ℕ
  m : ℕ

def Cell.get (z : Cell) (W : Occupancy) := W z.k z.i z.g z.c z.F z.G z.C
def Cell.size (z : Cell) := z.k + z.i + z.g + z.c
def Slot.get (z : Slot) (V : Samples) := V z.k z.i z.g z.F z.G z.m

structure Stream where
  u : ℕ
  q : ℕ
  early : ℕ
  late : ℕ
  digit : ℕ → ℕ → ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  bankCube : ℕ → Cube
  W : ℕ → Occupancy
  hu : 1 < u
  ha : ∀ n, 0 < a n

namespace Stream
variable (S : Stream)

def samples (n : ℕ) := Flow.sample (S.W n) S.q (S.a n) (S.b n)
def seed (z : Cell) := rootK S.u z.size (rootDigit S.digit z.k z.i z.g z.c z.F z.G z.C)
def p := ((S.u : ℚ)-1)/S.u
def data (n : ℕ) (z : Cell) :=
  dot (z.k+z.i) (entries (S.samples n) (z.k+z.i) z.g z.c z.G z.C) (S.bankCube n (z.k+z.i))

theorem seed_nonneg (z : Cell) (d : ℕ) : 0 ≤ S.seed z d := by
  apply rootK_nonneg S.hu
  unfold rootDigit
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by decide) _))
      (pow_nonneg (by decide) _)

variable {σ τ : Type} (cell : σ → Cell) (slot : τ → Slot)
def stateQ (n : ℕ) (x : σ) : ℚ := if n ≤ 6 then (cell x).get (S.W n) else 0
def sampleQ (n : ℕ) (i : τ) : ℚ := if n < 6 then (slot i).get (S.samples n) else 0

/-- The private state equations, exact linear decomposition and unpacking
obligations. The rounded inequalities follow from these equations. -/
structure Bridge (rows : ℕ → (x : σ) → Row σ (fun z => (cell z).size) x) where
  age : ℕ → τ → LinearRow σ
  cube : ℕ → σ → LinearRow τ
  raw : ℕ → σ → ℕ
  initial : S.W 0 = Flow.start S.digit S.u S.q S.early S.late
  clip : ∀ n, n < 6 → ∀ x, let z := cell x
    z.get (S.W (n+1)) = if z.k + z.i > 9 then 0 else
      z.get (Flow.trim S.late (Flow.price (S.samples n) (S.bankCube n)))
  factor : ∀ n x W, (rows n x).applyQ S.q W =
    (cube n x).eval (fun i => (age n i).eval W)
  ageGap : ∀ n i j, Gap 1 ((age n i).coeff j)
  unpackAge : ∀ n, n < 6 → ∀ i, let z := slot i
    (age n i).eval (S.stateQ cell n) =
      exactSample (S.W n) S.q (S.a n) (S.b n) z.k z.i z.g z.F z.G z.m
  unpackCube : ∀ n, n < 6 → ∀ x, (cell x).k + (cell x).i ≤ 9 →
    (cube n x).eval (S.sampleQ slot n) = (raw n x : ℚ) / ↑(2^500 : ℕ)
  carry : ∀ n, n < 6 → ∀ x, let z := cell x
    z.k + z.i ≤ 9 →
    Bits.part 1024 (S.data n z + (2^500-1) * Packet.units (z.k+z.i+(z.k+z.i)+1))
      (if z.F = 1 then z.k+z.i+1+z.k else z.k) = raw n x + (2^500-1)

variable {S cell slot} {rows : ℕ → (x : σ) → Row σ (fun z => (cell z).size) x}

def Bridge.trace (H : S.Bridge cell slot rows) (N : ℕ) :
    RoundedTrace rows τ S.q S.late
      (fun x => evalK N S.p S.q (cell x).size (S.seed (cell x))) where
  state := S.stateQ cell
  sample := S.sampleQ slot
  age := H.age
  cube := H.cube
  factor := H.factor
  ageGap := H.ageGap
  retained := by
    intro n x
    cases n with
    | zero =>
      simp only [stateQ, Nat.zero_le, if_true, H.initial]
      exact start_gap _ _ _ _ _ _ _ _ _ _ _ _
    | succ n =>
      by_cases hn : n < 6
      · rw [stateQ, if_pos (by omega), H.clip n hn x]
        split
        · left; simp
        · exact trim_gap _ _ _ _ _ _ _ _ _
      · rw [stateQ, if_neg (by omega)]
        exact Or.inl rfl
  initial := by
    intro x
    simp only [stateQ, Nat.zero_le, if_true, H.initial]
    exact start_upper _ _ _ _ _ _ _ _ _ _ _ _ _ S.hu
  zero := by
    intro n i hz
    unfold sampleQ
    split
    next hn =>
      rw [H.unpackAge n hn i] at hz
      exact sample_zero _ _ _ _ _ _ _ _ _ _ (S.ha n) hz
    · rfl
  ceilSample := by
    intro n i
    unfold sampleQ
    split
    next hn =>
      rw [H.unpackAge n hn i]
      exact sample_upper _ _ _ _ _ _ _ _ _ _ (S.ha n)
    · exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg
        (by unfold stateQ; split <;> simp) ((H.age n i).pos j)) zero_le_one
  nonneg := by
    intro n i
    unfold sampleQ
    split <;> simp
  ceilFee := by
    intro n x
    have hp : 0 ≤ (H.cube n x).eval (S.sampleQ slot n) + 1 :=
      add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg
        (by unfold sampleQ; split <;> simp) ((H.cube n x).pos j)) zero_le_one
    by_cases hn : n < 6
    · rw [stateQ, if_pos (by omega), H.clip n hn x]
      split
      · simpa using hp
      next h =>
        have hl := Nat.le_of_not_gt h
        rw [H.unpackCube n hn x hl]
        apply trim_price_upper
        exact ⟨fee_mask _ _ hl (by split <;> omega), H.carry n hn x hl⟩
    · rw [stateQ, if_neg (by omega)]
      exact hp

/-- The right side uses the same formal coefficients for every q whenever
the rows and initial digits are shared. Only the bridge is checked at q. -/
theorem Bridge.gross (H : S.Bridge cell slot rows) {N : ℕ} (hq : S.q ≤ N)
    {L : ℚ} (hL : 1 < L) (hlate : L ≤ S.late) (out : LinearRow σ) :
    out.eval (fun x => ((cell x).get (S.W 6) : ℚ)) ≤ inflation L ^ 13 *
      out.eval (fun x => evalK N S.p S.q (cell x).size
        (formalRun rows N (fun z => S.seed (cell z)) 6 x)) := by
  have hp : 0 ≤ S.p := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast S.hu.le)) (Nat.cast_nonneg _)
  exact (H.trace N).gross_six hq S.p (fun z => S.seed (cell z))
    hL hlate hp (fun z => S.seed_nonneg (cell z)) out

#print axioms Bridge.trace
#print axioms Bridge.gross
end Stream
end WarmCore.Intake.Shadow
