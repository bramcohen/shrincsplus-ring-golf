import Uniform2752CapSound
import Alias29PortCaps

/-! HT3 of docs/archive/Uniform2753Frozen.md, lines 12 and 85–87.
The two witnesses at each depth bound the shortage of uniform residue
matches for the original lists and for lists reduced by two. All witnesses
are checked here. Only the root uses the older power-of-two test, with
the same parameters as Alias29Shortage.s3_0. -/

namespace Uniform2752.Top
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

def PairBounds (b n t : ℕ) : Prop :=
  pT (Fin b) n n t ≤ 1023 / 2 ^ 150 ∧
  pT (Fin b) (n-2) (n-2) t ≤ 1023 / 2 ^ 110

theorem pair0 : PairBounds 524288 7183 1 :=
  ⟨ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel),
   ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel)⟩

theorem pair1 : PairBounds 256 1492 7183 :=
  ⟨modulus_sound 256 1492 7182 44598 3640 55 140 (by decide) (by decide +kernel),
   modulus_sound 256 1490 7182 44364 3643 55 100 (by decide) (by decide +kernel)⟩

theorem pair2 : PairBounds 128 543 1492 :=
  ⟨modulus_sound 128 543 1491 35782 3317 55 140 (by decide) (by decide +kernel),
   modulus_sound 128 541 1491 35516 3321 55 100 (by decide) (by decide +kernel)⟩

theorem pair3 : PairBounds 56 263 543 :=
  ⟨modulus_sound 56 263 542 43242 3168 55 140 (by decide) (by decide +kernel),
   modulus_sound 56 261 542 42833 3170 55 100 (by decide) (by decide +kernel)⟩

theorem pair4 : PairBounds 32 180 263 :=
  ⟨modulus_sound 32 180 262 52496 3109 55 140 (by decide) (by decide +kernel),
   modulus_sound 32 178 262 51925 3108 55 100 (by decide) (by decide +kernel)⟩

theorem pair5 : PairBounds 16 144 180 :=
  ⟨modulus_sound 16 144 179 82052 3312 55 140 (by decide) (by decide +kernel),
   modulus_sound 16 142 179 81045 3308 55 100 (by decide) (by decide +kernel)⟩

theorem pair6 : PairBounds 16 140 144 :=
  ⟨modulus_sound 16 140 143 78995 3257 55 140 (by decide) (by decide +kernel),
   modulus_sound 16 138 143 77992 3252 55 100 (by decide) (by decide +kernel)⟩

#print axioms pair0
#print axioms pair1
#print axioms pair2
#print axioms pair3
#print axioms pair4
#print axioms pair5
#print axioms pair6
end Uniform2752.Top
