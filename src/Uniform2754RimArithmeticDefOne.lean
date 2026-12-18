import Uniform2754RimArithmeticDefOneValues
import Uniform2754RimArithmeticDefDegree
import Uniform2754RimArithmeticEndCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- Splitting parity allows natural-number extraction without borrowing.
The extra eight bits cover 4^4 signed selection multiplicities. -/
theorem onePacked_digit (c i : ℕ) (hc : c ≤ 77) (odd : Bool) :
    onePacked c odd / (2^1544)^i % (2^1544) =
    polar 4 odd (fun p => (poolPoly (opened p) c 1 words).coeff i) := by
  let P := polar 4 odd (fun p => poolPoly (opened p) c 1 words)
  have hm : P.eval 1 < 2^1544 := by
    unfold P
    rw [polar_eval]
    apply lt_of_le_of_lt (polar_bound _ _ _ (2^1536 - 1) ?_)
    · decide +kernel
    intro p hp
    have e := poolPoly_mass (opened p) c 1 (by simp [opened,hp]) (by omega)
    exact Nat.le_sub_one_of_lt e
  simpa only [P,polar_eval,polar_coeff,poolPoly_eval,onePacked,oneBank_eval] using
    packed_digit i (2^1544) P hm

def massOne (c i : ℕ) : ℤ :=
  (32400:ℤ)^(78-c-1) *
    ((((onePairs c).1 / (2^1544)^i % (2^1544) : ℕ) : ℤ) -
     (((onePairs c).2 / (2^1544)^i % (2^1544) : ℕ) : ℤ))

theorem massOne_eq (c i : ℕ) (hc : c ≤ 77) :
    massOne c i = selections 4 (fun p => (kernel (opened p) c 1 i : ℤ)) := by
  rw [massOne,onePairs_eq _ hc,onePair]
  simp only [onePacked_digit c i hc,polar_sub,poolPoly_coeff,kernel,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem massOpened_eq (g : Pattern → ℤ) :
    selections 4 (fun p => g (opened p)) = Pool.eval Pool.massPatterns g := by
  have h : (Pool.massPatterns.map fun z => (opened (bits z.1),z.2)) = Pool.massPatterns := by
    decide +kernel
  rw [mass_bits_eq]
  simpa only [Pool.eval,List.map_map,Function.comp_def] using congrArg (fun L => Pool.eval L g) h

theorem massOne_pool (c i : ℕ) (hc : c ≤ 77) :
    massOne c i = Pool.eval Pool.massPatterns (fun p => (kernel p c 1 i : ℤ)) := by
  rw [massOne_eq c i hc]
  exact massOpened_eq (fun p => (kernel p c 1 i : ℤ))

#print axioms massOne_pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
