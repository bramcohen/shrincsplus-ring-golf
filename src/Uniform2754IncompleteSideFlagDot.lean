import Uniform2754IncompleteSideSweepIsolate
import Uniform2754IncompleteSideDigitVec

namespace Uniform2754.SideEval.Wide
open Finset Alias29.Radix
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

/-- The two positions in a balanced pair need not use the same flag lane. -/
def flagDot (n k l a b : ℕ) :=
  ((isolate 128 4 n k a * isolate 128 4 n l b) >>> ((n-1)*512)) &&& (2^512-1)

theorem flagDotEq {n k l a b : ℕ} (hn : 0 < n) (small : n ≤ 2048)
    (hk : k < 4) (hl : l < 4) (ha : a < 2^(n*512)) (hb : b < 2^(n*512)) :
    flagDot n k l a b =
      ∑ i ∈ range n, digit 128 (i*4+k) a * digit 128 ((n-1-i)*4+l) b := by
  have digitBound (z i : ℕ) : digit 128 i z < 2^128 := Nat.mod_lt _ (by decide)
  have lim (i : ℕ) (_ : i < n) (j : ℕ) (_ : j < n) :
      n*n*(digit 128 (i*4+k) a * digit 128 (j*4+l) b) < 2^512 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul small small)
      (Nat.mul_le_mul (digitBound _ _).le (digitBound _ _).le))
      (by decide +kernel : 2048*2048*((2:ℕ)^128*2^128) < 2^512)
  have isolateDigit (z u : ℕ) (hz : z < 2^(n*512)) (hu : u < 4) :
      isolate 128 4 n u z = vec 512 n (fun i => digit 128 (i*4+u) z) := by
    have e := isolateEq (by decide : 0 < 128) hu (n := n)
      (f := fun i => digit 128 i z) (fun i _ => digitBound _ _)
    rw [vecDigit,Nat.mul_assoc,Nat.mod_eq_of_lt hz] at e
    exact e
  rw [flagDot,isolateDigit a k ha hk,isolateDigit b l hb hl]
  exact coeff 512 n (fun i => digit 128 (i*4+k) a) (fun i => digit 128 (i*4+l) b) hn lim

#print axioms flagDotEq
end Uniform2754.SideEval.Wide
