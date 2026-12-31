import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointPilot22
import Uniform2754ChainRadiusProofJointPropose22
namespace RadiusMini.Propose
open WarmMini
set_option maxRecDepth 44000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 750000
def front0ops (B : Nat) : Array Op := #[
  ⟨2, 0x0, fun _ => (132096+512*B)⟩,
  ⟨6, 0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000, fun _ => (66560+256*B)⟩,
  ⟨14, 0x222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222122222211222200000, fun _ => (33792+128*B)⟩,
  ⟨30, 0x222121222222222222121222222222222121222222222222121222222222222121222222222222121222222222222121222222222222121222222222222222222222222222222222222222222222222222222222222222222222222222222212222222222222200000, fun _ => (17408+64*B)⟩,
  ⟨62, 0x222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222000000, fun _ => (9216+32*B)⟩,
  ⟨126, 0x222222222222222222222222222222222222222222222221222222222222222222222222222222222222222222222222222222222222221222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222000000, fun _ => (5120+16*B)⟩,
  ⟨254, 0x222222222222212222222222222222222222222222222222222222222222222222222222222212222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222220000000, fun _ => (3072+8*B)⟩]
def front1ops (B : Nat) : Array Op := #[
  ⟨2, 0x0, fun _ => (66560+384*B)⟩,
  ⟨6, 0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000, fun _ => (33792+192*B)⟩,
  ⟨14, 0x222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222122222211222200000, fun _ => (17408+96*B)⟩,
  ⟨30, 0x222121222222222222121222222222222121222222222222121222222222222121222222222222121222222222222121222222222222121222222222222222222222222222222222222222222222222222222222222222222222222222222212222222222222200000, fun _ => (9216+48*B)⟩,
  ⟨62, 0x222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222000000, fun _ => (5120+24*B)⟩,
  ⟨126, 0x222222222222222222222222222222222222222222222221222222222222222222222222222222222222222222222222222222222222221222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222000000, fun _ => (3072+12*B)⟩,
  ⟨254, 0x222222222222212222222222222222222222222222222222222222222222222222222222222212222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222220000000, fun _ => (1024+2*B)⟩]
def frontWord (n : Nat) :=
  let B := 2^(64*n+32)
  let zero := front0ops B
  let one := front1ops B
  Id.run ((compute zero zero.size n 419).run' {}) +
    if n=0 then 0 else WarmMini.coeff * ((1024+2*B)*Id.run ((compute one one.size (n-1) 179).run' {}))
def allFront22 : List Nat := (List.range 23).map frontWord
-- Proposals only. The verified lemmas below check every entry against Pilot22.pay.
def frontWords : List Nat := eval% allFront22
def firstValue (n : Nat) := frontWords[n]?.getD 0
def firstGuard (n : Nat) := Pilot22.pay 1 n < 2^(64*n+32) ∧
  Pilot22.pay (2^(64*n+32)) n = firstValue n
theorem verified0 : firstGuard 0 := by unfold firstGuard;decide +kernel
theorem verified1 : firstGuard 1 := by unfold firstGuard;decide +kernel
theorem verified2 : firstGuard 2 := by unfold firstGuard;decide +kernel
theorem verified3 : firstGuard 3 := by unfold firstGuard;decide +kernel
theorem verified4 : firstGuard 4 := by unfold firstGuard;decide +kernel
theorem verified5 : firstGuard 5 := by unfold firstGuard;decide +kernel
theorem verified6 : firstGuard 6 := by unfold firstGuard;decide +kernel
theorem verified7 : firstGuard 7 := by unfold firstGuard;decide +kernel
theorem verified8 : firstGuard 8 := by unfold firstGuard;decide +kernel
theorem verified9 : firstGuard 9 := by unfold firstGuard;decide +kernel
theorem verified10 : firstGuard 10 := by unfold firstGuard;decide +kernel
theorem verified11 : firstGuard 11 := by unfold firstGuard;decide +kernel
theorem verified12 : firstGuard 12 := by unfold firstGuard;decide +kernel
theorem verified13 : firstGuard 13 := by unfold firstGuard;decide +kernel
theorem verified14 : firstGuard 14 := by unfold firstGuard;decide +kernel
theorem verified15 : firstGuard 15 := by unfold firstGuard;decide +kernel
theorem verified16 : firstGuard 16 := by unfold firstGuard;decide +kernel
theorem verified17 : firstGuard 17 := by unfold firstGuard;decide +kernel
theorem verified18 : firstGuard 18 := by unfold firstGuard;decide +kernel
theorem verified19 : firstGuard 19 := by unfold firstGuard;decide +kernel
theorem verified20 : firstGuard 20 := by unfold firstGuard;decide +kernel
theorem verified21 : firstGuard 21 := by unfold firstGuard;decide +kernel
theorem verified22 : firstGuard 22 := by unfold firstGuard;decide +kernel
theorem firstOK : ∀ n : Fin 23, firstGuard n.val
  | 0 => verified0
  | 1 => verified1
  | 2 => verified2
  | 3 => verified3
  | 4 => verified4
  | 5 => verified5
  | 6 => verified6
  | 7 => verified7
  | 8 => verified8
  | 9 => verified9
  | 10 => verified10
  | 11 => verified11
  | 12 => verified12
  | 13 => verified13
  | 14 => verified14
  | 15 => verified15
  | 16 => verified16
  | 17 => verified17
  | 18 => verified18
  | 19 => verified19
  | 20 => verified20
  | 21 => verified21
  | 22 => verified22
  | ⟨n+23,h⟩ => by omega
#print axioms firstOK
#print axioms verified0
#print axioms verified1
#print axioms verified2
#print axioms verified3
#print axioms verified4
#print axioms verified5
#print axioms verified6
#print axioms verified7
#print axioms verified8
#print axioms verified9
#print axioms verified10
#print axioms verified11
#print axioms verified12
#print axioms verified13
#print axioms verified14
#print axioms verified15
#print axioms verified16
#print axioms verified17
#print axioms verified18
#print axioms verified19
#print axioms verified20
#print axioms verified21
#print axioms verified22
end RadiusMini.Propose
