import Uniform2752WalkGuardSeedStep
import Uniform2754ChainWarmProofTraceShadowCarry

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.1–3.2 of the note Uniform2754WorkerThreeWalkGuard: a sample is the ceiling of a
polynomial coefficient. Under the age guard `foldAge W q a b 1 k i g F G < large` the extracted
digit of the packed bank `Flow.aged` is the coefficient of `foldPoly` (`aged_part`, from
`foldAge_part_coeff`), so the sample at `m` is at most `coeff / a^(q-(k+i+g)) + 1`
(`sample_ceil_le`, from `ceil_le`). -/
namespace WarmCore.Intake.Light
open WarmCore.Token WarmCore.Intake

theorem aged_part (W : Occupancy) (q a b k i g F G m : Nat)
    (h : foldAge W q a b 1 k i g F G < large) :
    WarmCore.Bits.part 1024 (Flow.aged W q a b k i g F G) m =
      (foldPoly W q a b k i g F G).coeff m := by
  unfold Flow.aged
  rw [Flow.memo_eq]
  exact foldAge_part_coeff W q a b k i g F G m h

theorem sample_ceil_le (W : Occupancy) (q a b k i g F G m : Nat) (ha : 1 ≤ a)
    (h : foldAge W q a b 1 k i g F G < large) :
    Flow.sample W q a b k i g F G m ≤
      (foldPoly W q a b k i g F G).coeff m / a ^ (q - (k + i + g)) + 1 := by
  unfold Flow.sample
  try dsimp only
  rw [aged_part W q a b k i g F G m h]
  exact ceil_le _ _ (pow_pos (by omega) _)

#print axioms aged_part
#print axioms sample_ceil_le
end WarmCore.Intake.Light
