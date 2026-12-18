import Uniform2754RimArithmeticDefOneCore
import Uniform2754RimArithmeticDefDegree
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1800000

/-- The first slot has exactly one closed primary position. -/
def halfOpen (left : Bool) : List Bool → Pattern
  | [] => []
  | s::p => (s,left,!left)::opened p

theorem halfOpen_length (left : Bool) (p : List Bool) :
    (halfOpen left p).length = p.length := by
  cases p <;> simp [halfOpen,opened]

def parityRead (g : List Bool → Pattern) (c f : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd (fun p => packedRanks (g p) c f (2^1544))

/-- Each parity contains at most 4^4 copies of the largest rank mass. -/
theorem parityRead_digit (g : List Bool → Pattern)
    (hg : ∀ p, (g p).length = p.length) (c f i : ℕ) (hc : c+f ≤ 78) (odd : Bool) :
    parityRead g c f odd / (2^1544)^i % (2^1544) =
    polar 4 odd (fun p => (poolPoly (g p) c f words).coeff i) := by
  let P := polar 4 odd (fun p => poolPoly (g p) c f words)
  have hm : P.eval 1 < 2^1544 := by
    unfold P
    rw [polar_eval]
    apply lt_of_le_of_lt (polar_bound _ _ _ (2^1536 - 1) ?_)
    · decide +kernel
    intro p hp
    exact Nat.le_sub_one_of_lt (poolPoly_mass _ _ _ ((hg p).trans hp) hc)
  simpa only [P,polar_eval,polar_coeff,poolPoly_eval,parityRead] using
    packed_digit i (2^1544) P hm

def parityDigit (c f i : ℕ) (pair : ℕ × ℕ) : ℤ :=
  (32400:ℤ)^(78-c-f) *
    (((pair.1 / (2^1544)^i % (2^1544) : ℕ) : ℤ) -
     ((pair.2 / (2^1544)^i % (2^1544) : ℕ) : ℤ))

theorem parityDigit_eq (g : List Bool → Pattern)
    (hg : ∀ p, (g p).length = p.length) (c f i : ℕ) (hc : c+f ≤ 78) :
    parityDigit c f i (parityRead g c f false,parityRead g c f true) =
    selections 4 (fun p => (kernel (g p) c f i : ℤ)) := by
  simp only [parityDigit,parityRead_digit g hg c f i hc,polar_sub,poolPoly_coeff,kernel,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms parityDigit_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
