import Uniform2754TransportBottomDriverLiveReserve
import Alias29JointWord

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M1 of the comparison build plan (A38), lane IA: the rational rate table of the extended meter and the convex reserve step.
`ActionRate` (`k` calls, `fee`, `hit`), `ActionRate.Valid` (`0 <= fee <= k*floorQ`, `0 <= hit <= 1`, `fee + hit <= k*floorQ + (1 - decayC^k)` with `decayC = 1 - (Alt131.c - floorQ)`, i.e.
`fee + hit <= Stopped.cost Alt131.c k`), the fourteen rows `actionTable2752 : Fin 14 -> ActionRate` (11 ordinary, 3 grouped) with `actionTable2752_valid`, `ActionRate.valid_of_grouped`,
and `ext_reserve_step`: for `floorQ <= x <= 1`, `Alt131.c <= x`, a valid rate `r`, `n`, and Props `past seen`,
`ofReal r.fee + (ofReal r.hit * reserve x n True + ofReal (1 - r.hit) * reserve x n (past \/ seen)) <= reserve x (n + r.k) (past \/ seen)`.
Adapted from the signatures of A38 M1 and from `local_add` (Uniform2754TransportBottomDriverLiveReserve); changes against the proposal: (1) `Valid` has the extra conjunct `hit <= 1` (needed to split `1 = hit + (1-hit)` in the reserve step:
without it the claim is false for `hit > 1`); it holds for all rows and `valid_of_grouped` gets it from `b <= 1 - (1-c)^k <= 1`; (2) `floorQ` is `Short2755.Windows.floorQ` (not `External.floorQ`), `floor_nonneg` is
`Stopped.floor_nonneg`; (3) `Menu.c` (Uniform2754Menu 94) and `Alt131.c` (Alt131 104) are the same number `(2^59 + 131)/(131 * 2^179)`; the table checks use `Menu.exact_limits` and `Alt131.charges`.
Proof of the step: with `u = 1 - (x - floorQ)`, `dc = decayC`, `u <= dc` (from `Alt131.c <= x`), both reserve cases reduce to rational inequalities
(`past \/ seen` true: `fee <= k*floorQ`; false: `0 <= (k*floorQ - fee)*(1 - u^n) + u^n*(k*floorQ + 1 - u^k - fee - hit)`, using `u^k <= dc^k`).
Status of the inputs: none open (kernel-checked table, status (a)); `rateOffer2752` uses `K_HIT_144 = 128070` (`128070 * 131 = 16777170 <= 2^8 * 2^16`). Joint satisfiability: the all-zero row is valid.
-/
set_option autoImplicit false

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
open scoped ENNReal
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Stopped (allowance unused cost bounds decay floor_nonneg)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Alt131)
open Uniform2754.Compiler.Tape (reserve fullCost)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

structure ActionRate where
  k : ℕ
  fee : ℚ
  hit : ℚ

def decayC : ℚ := 1 - (Alt131.c - floorQ)

def ActionRate.Valid (r : ActionRate) : Prop :=
  0 ≤ r.fee ∧ r.fee ≤ r.k * floorQ ∧ 0 ≤ r.hit ∧ r.hit ≤ 1 ∧
    r.fee + r.hit ≤ r.k * floorQ + (1 - decayC ^ r.k)

instance (r : ActionRate) : Decidable r.Valid := by
  unfold ActionRate.Valid
  infer_instance

theorem ActionRate.valid_of_grouped {k : ℕ} {b : ℚ}
    (hk : 1 ≤ k) (hb0 : 0 ≤ b) (hb : b ≤ 1 - (1 - Alt131.c) ^ k) :
    ActionRate.Valid ⟨k, 0, b⟩ := by
  have p : 0 ≤ floorQ := by decide +kernel
  have lo : floorQ ≤ Alt131.c := by decide +kernel
  have hi : Alt131.c ≤ 1 := by decide +kernel
  have s := Short2755.Primary.RootGame.Alias29.External.split_at (x := Alt131.c) k lo hi
  have pw : 0 ≤ (1 - Alt131.c) ^ k := pow_nonneg (by linarith) _
  refine ⟨le_rfl, ?_, hb0, ?_, ?_⟩
  · show (0:ℚ) ≤ k * floorQ
    positivity
  · show b ≤ 1
    linarith
  · show 0 + b ≤ k * floorQ + (1 - decayC ^ k)
    unfold decayC
    linarith

def rateC : ℚ := 1 / (131 * 2^121) + 1 / 2^185
def rateV : ℚ := 1 / (135 * 2^121) + 1 / 2^185
def rateM : ℚ := 2 * rateC
def rateP0 : ℚ := 1 / (131 * 2^121 - 33 : ℚ)
def rateOffer2752 : ℚ := (Alias29.Images.FieldTree.Sr.K_HIT_144 : ℚ) / 2^144
def ratePk3 : ℚ := (1 + 1 / 2^129) / ((2^128 / 5 : ℕ) : ℚ)

def actionTable2752 : Fin 14 → ActionRate
  | 0  => ⟨1, 0, 0⟩
  | 1  => ⟨1, Uniform2754.Menu.Transport.Probe.ceiling, Uniform2754.Menu.m⟩
  | 2  => ⟨1, Uniform2754.Menu.m, Uniform2754.Menu.m⟩
  | 3  => ⟨1, 0, 2 * Uniform2754.Menu.m⟩
  | 4  => ⟨1, 0, rateM⟩
  | 5  => ⟨1, 0, rateOffer2752⟩
  | 6  => ⟨1, floorQ, 0⟩
  | 7  => ⟨1, floorQ, rateV⟩
  | 8  => ⟨1, rateV, rateC⟩
  | 9  => ⟨1, rateC, rateC⟩
  | 10 => ⟨1, rateP0, rateC⟩
  | 11 => ⟨0, 0, 0⟩
  | 12 => ⟨2, 0, 2 * rateM⟩
  | 13 => ⟨3, 0, ratePk3⟩

theorem actionTable2752_valid_all : ∀ i : Fin 14, (actionTable2752 i).Valid := by
  decide +kernel

theorem actionTable2752_valid (i : Fin 14) : (actionTable2752 i).Valid :=
  actionTable2752_valid_all i

theorem lhs_eq (fee hit A B : ℚ) (h0 : 0 ≤ fee) (hh0 : 0 ≤ hit) (hh1 : hit ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ENNReal.ofReal (fee:ℝ) + (ENNReal.ofReal (hit:ℝ) * ENNReal.ofReal (A:ℝ) +
      ENNReal.ofReal ((1 - hit : ℚ):ℝ) * ENNReal.ofReal (B:ℝ)) =
    ENNReal.ofReal ((fee + (hit * A + (1 - hit) * B) : ℚ):ℝ) := by
  have h1 : 0 ≤ (1 - hit : ℚ) := by linarith
  rw [← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hh0), ← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr h1),
    ← ENNReal.ofReal_add (mul_nonneg (Rat.cast_nonneg.mpr hh0) (Rat.cast_nonneg.mpr hA))
      (mul_nonneg (Rat.cast_nonneg.mpr h1) (Rat.cast_nonneg.mpr hB)),
    ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr h0)
      (add_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hh0) (Rat.cast_nonneg.mpr hA))
        (mul_nonneg (Rat.cast_nonneg.mpr h1) (Rat.cast_nonneg.mpr hB)))]
  congr 1
  push_cast
  ring

theorem ext_reserve_step {x : ℚ} (lo : floorQ ≤ x) (hi : x ≤ 1) (small : Alt131.c ≤ x)
    (r : ActionRate) (hr : r.Valid) (n : ℕ) (past seen : Prop) :
    ENNReal.ofReal (r.fee : ℝ) +
      (ENNReal.ofReal (r.hit : ℝ) * reserve x n True +
        ENNReal.ofReal ((1 - r.hit : ℚ) : ℝ) * reserve x n (past ∨ seen)) ≤
      reserve x (n + r.k) (past ∨ seen) := by
  obtain ⟨hf0, hf1, hh0, hh1, hv⟩ := hr
  have p : 0 ≤ floorQ := by decide +kernel
  have dx := Short2755.Primary.RootGame.Alias29.External.Stopped.decay x lo hi
  have nF : ∀ m : ℕ, 0 ≤ (floorQ * m + 1 : ℚ) := fun m => by positivity
  have nA : ∀ m : ℕ, 0 ≤ cost x m := fun m => (bounds lo hi m).1
  have pF : ∀ m : ℕ, fullCost x m = ENNReal.ofReal ((floorQ * m + 1 : ℚ) : ℝ) := fun m => rfl
  have pA : ∀ m : ℕ, allowance x m = ENNReal.ofReal ((cost x m : ℚ) : ℝ) := fun m => rfl
  by_cases hP : past ∨ seen
  · rw [show reserve x n True = fullCost x n from if_pos trivial,
      show reserve x n (past ∨ seen) = fullCost x n from if_pos hP,
      show reserve x (n + r.k) (past ∨ seen) = fullCost x (n + r.k) from if_pos hP]
    rw [pF, lhs_eq r.fee r.hit _ _ hf0 hh0 hh1 (nF n) (nF n), pF]
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    push_cast
    nlinarith
  · rw [show reserve x n True = fullCost x n from if_pos trivial,
      show reserve x n (past ∨ seen) = allowance x n from if_neg hP,
      show reserve x (n + r.k) (past ∨ seen) = allowance x (n + r.k) from if_neg hP]
    rw [pF, pA, lhs_eq r.fee r.hit _ _ hf0 hh0 hh1 (nF n) (nA n), pA]
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    set u : ℚ := 1 - (x - floorQ) with hu
    have u0 : 0 ≤ u := dx.1
    have u1 : u ≤ 1 := dx.2
    have udc : u ≤ decayC := by
      unfold decayC
      linarith
    have uk : u ^ r.k ≤ decayC ^ r.k := pow_le_pow_left₀ u0 udc _
    have un : u ^ n ≤ 1 := pow_le_one₀ u0 u1
    have un0 : 0 ≤ u ^ n := pow_nonneg u0 _
    have key : 0 ≤ (r.k * floorQ - r.fee) * (1 - u ^ n) +
        u ^ n * (r.k * floorQ + 1 - u ^ r.k - r.fee - r.hit) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg un0 (by linarith))
    unfold cost
    try rw [← hu]
    rw [pow_add, Nat.cast_add]
    nlinarith [key]

#print axioms ActionRate.valid_of_grouped
#print axioms actionTable2752_valid
#print axioms ext_reserve_step
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
