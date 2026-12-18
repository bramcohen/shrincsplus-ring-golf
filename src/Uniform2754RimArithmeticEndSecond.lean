import Uniform2754RimArithmeticEndLast
import Uniform2754RimArithmeticEndLagValues
import Uniform2754RimArithmeticEndLinear
import Uniform2754RimArithmeticDefDegree

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem lag_length (s : List Bool) : (lag s).length = s.length := by
  have h (b : Bool) : (lagFrom b s).length = s.length := by
    induction s generalizing b with
    | nil => rfl
    | cons _ s ih => simp only [lagFrom,List.length_cons,ih]
  exact h false

theorem lag_digit (c i : ℕ) (hc : c ≤ 77) (odd : Bool) :
    lagValue c odd / (2^1544)^i % (2^1544) =
    polar 4 odd (fun p => (poolPoly (lag p) c 1 words).coeff i) := by
  let P := polar 4 odd (fun p => poolPoly (lag p) c 1 words)
  have hm : P.eval 1 < 2^1544 := by
    unfold P
    rw [polar_eval]
    apply lt_of_le_of_lt (polar_bound _ _ _ (2^1536 - 1) ?_)
    · decide +kernel
    intro p hp
    exact Nat.le_sub_one_of_lt (poolPoly_mass (lag p) c 1 (by rw [lag_length,hp]) (by omega))
  simpa only [P,polar_eval,polar_coeff,poolPoly_eval,lagValue,lagBank_eval] using
    packed_digit i (2^1544) P hm

def lagPacked (c i : ℕ) : ℤ :=
  (32400:ℤ)^(78-c-1) *
    ((((lagPairs c).1 / (2^1544)^i % (2^1544) : ℕ) : ℤ) -
     (((lagPairs c).2 / (2^1544)^i % (2^1544) : ℕ) : ℤ))

theorem lagPacked_eq (c i : ℕ) (hc : c ≤ 77) :
    lagPacked c i = selections 4 (fun s => (kernel (lag s) c 1 i : ℤ)) := by
  rw [lagPacked,lagPairs_eq _ hc,lagPair]
  simp only [lag_digit c i hc,polar_sub,poolPoly_coeff,kernel,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- Each available side or target test has exactly half the signed
multiplicity obtained by opening both after a selected slot. -/
def costOne (c i : ℕ) : ℤ := lagPacked c i / 2

theorem costOne_eq (c i : ℕ) (hc : c ≤ 77) :
    costOne c i = Pool.eval Pool.costPatterns (fun p => (kernel p c 1 i : ℤ)) := by
  rw [costOne,lagPacked_eq c i hc,lagSum]
  omega

#print axioms costOne_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
