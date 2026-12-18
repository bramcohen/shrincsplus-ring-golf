import Uniform2754RimArithmeticEndCuts
import Uniform2754RimArithmeticEndLastValues

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

private def terminalBits (p : List Bool) := blank (p++[true])

private theorem terminal_eval (s : List Bool) (c : ℕ) :
    ((abCompressed (s++[true])).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1300)^c).sum =
      packedRanks (terminalBits s) c 0 (2^1300) := by
  rw [abCompressed_eq _ (fun a b => (a+b*2^1300)^c),abLookup_eq,List.map_map]
  simp only [packedRanks,terminalBits,blank,pow_zero,mul_one,Function.comp_def]

private theorem last_digit (c i : ℕ) (hc : c ≤ 78) (odd : Bool) :
    lastValue c odd / (2^1300)^i % (2^1300) =
      polar 3 odd (fun p => (poolPoly (terminalBits p) c 0 words).coeff i) := by
  let P := polar 3 odd (fun p => poolPoly (terminalBits p) c 0 words)
  have hm : P.eval 1 < 2^1300 := by
    unfold P
    rw [polar_eval]
    apply lt_of_le_of_lt (polar_bound _ _ _ (2025 * (2^16)^78) ?_)
    · decide +kernel
    intro p hp
    exact centerMass _ _ (by simp [terminalBits,blank,hp]) hc
  simpa only [P,polar_eval,poolPoly_eval,polar_coeff,lastValue,terminal_eval] using
    packed_digit i (2^1300) P hm

def lastPacked (c i : ℕ) : ℤ := centerDigit c i (lastPairs c).1 (lastPairs c).2

theorem lastPacked_eq (c i : ℕ) (hc : c ≤ 78) :
    lastPacked c i = selections 3 (fun b => (kernel (blank (b++[true])) c 0 i : ℤ)) := by
  rw [lastPacked,lastPairs_eq _ hc,lastPair,centerDigit]
  simp only [last_digit c i hc,polar_sub,poolPoly_coeff,kernel,
    terminalBits,Nat.sub_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem firstPacked_eq (c i : ℕ) (hc : c ≤ 78) (g : Cut → ℤ) :
    Pool.eval Pool.firstByCut (fun z => (kernel z.1 c 0 i : ℤ) * g z.2) =
      lastPacked c i * (g (0,1) + g (1,0) - 2 * g (0,0)) := by
  rw [lastPacked_eq c i hc]
  simpa only [kernel_bits] using cut_reduction (fun s => (kernel (blank s) c 0 i : ℤ)) g

#print axioms firstPacked_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
