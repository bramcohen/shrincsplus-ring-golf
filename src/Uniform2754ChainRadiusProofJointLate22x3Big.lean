import Mathlib.Tactic.Eval
import Uniform2754ChainWarmProofMiniGrid
import Uniform2754ChainRadiusProofJointSpecial22
namespace WarmMini.Tail.Late22x3Big
set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000
def v4 (L B n : Nat) := if n=0 then 66560+768*B+(68608+1024*B)*B^(L+1) else 121344+768*B+(161792+1024*B)*B^(L+1)
def dx4 (L B : Nat) : Row := row 0x0 4 (v4 L B) (fun n prev k => draw 4 k (v4 L B n) prev) noMore fixed
def v12 (L B n : Nat) := if n=0 then 33792+384*B+(71680+1024*B)*B^(L+1) else 60672+384*B+(161792+1024*B)*B^(L+1)
def dx12 (L B : Nat) : Row := row 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555000000000 12 (v12 L B) (fun n prev k => draw 4 k (v4 L B n) prev + draw 12 k (v12 L B n) prev) (dx4 L B) fixed
def v28 (L B n : Nat) := if n=0 then 17408+192*B+(69632+768*B)*B^(L+1) else 30336+192*B+(121344+768*B)*B^(L+1)
def dx28 (L B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaa9555aaaaaaa9a555555555554000000000000000 28 (v28 L B) (fun n prev k => draw 4 k (v4 L B n) prev + draw 12 k (v12 L B n) prev + draw 28 k (v28 L B n) prev) (dx12 L B) fixed
def v60 (L B n : Nat) := if n=0 then 9216+96*B+(36864+384*B)*B^(L+1) else 15168+96*B+(60672+384*B)*B^(L+1)
def dx60 (L B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaa955555aaaaaaaaaaaaaaaaaaaaaa80000000000000000000 60 (v60 L B) (fun n prev k => draw 4 k (v4 L B n) prev + draw 12 k (v12 L B n) prev + draw 28 k (v28 L B n) prev + draw 60 k (v60 L B n) prev) (dx28 L B) fixed
def v124 (L B n : Nat) := if n=0 then 5120+48*B+(20480+192*B)*B^(L+1) else 7584+48*B+(30336+192*B)*B^(L+1)
def dx124 (L B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000000000000000 124 (v124 L B) (fun n prev k => draw 4 k (v4 L B n) prev + draw 12 k (v12 L B n) prev + draw 28 k (v28 L B n) prev + draw 60 k (v60 L B n) prev + draw 124 k (v124 L B n) prev) (dx60 L B) fixed
def v252 (L B n : Nat) := if n=0 then 3072+24*B+(4096+64*B)*B^(L+1) else 3792+24*B+(10112+64*B)*B^(L+1)
def dx252 (L B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000000000 252 (v252 L B) (fun n prev k => draw 4 k (v4 L B n) prev + draw 12 k (v12 L B n) prev + draw 28 k (v28 L B n) prev + draw 60 k (v60 L B n) prev + draw 124 k (v124 L B n) prev + draw 252 k (v252 L B n) prev) (dx124 L B) fixed
def v508 (L B n : Nat) := if n=0 then 1024+4*B+(0+0*B)*B^(L+1) else 1024+4*B+(0+0*B)*B^(L+1)
def dx508 (L B : Nat) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000 508 (v508 L B) (fun n prev k => draw 4 k (v4 L B n) prev + draw 12 k (v12 L B n) prev + draw 28 k (v28 L B n) prev + draw 60 k (v60 L B n) prev + draw 124 k (v124 L B n) prev + draw 252 k (v252 L B n) prev + draw 508 k (v508 L B n) prev) (dx252 L B) fixed
def pay (h B n : Nat) := dx508 n B n h
def expected10 : Nat → Nat
  | 0 => eval% (RadiusMini.Propose.isolate 3 256 0)
  | 1 => eval% (RadiusMini.Propose.isolate 3 256 1)
  | 2 => eval% (RadiusMini.Propose.isolate 3 256 2)
  | 3 => eval% (RadiusMini.Propose.isolate 3 256 3)
  | 4 => eval% (RadiusMini.Propose.isolate 3 256 4)
  | 5 => eval% (RadiusMini.Propose.isolate 3 256 5)
  | 6 => eval% (RadiusMini.Propose.isolate 3 256 6)
  | 7 => eval% (RadiusMini.Propose.isolate 3 256 7)
  | 8 => eval% (RadiusMini.Propose.isolate 3 256 8)
  | 9 => eval% (RadiusMini.Propose.isolate 3 256 9)
  | 10 => eval% (RadiusMini.Propose.isolate 3 256 10)
  | 11 => eval% (RadiusMini.Propose.isolate 3 256 11)
  | 12 => eval% (RadiusMini.Propose.isolate 3 256 12)
  | 13 => eval% (RadiusMini.Propose.isolate 3 256 13)
  | 14 => eval% (RadiusMini.Propose.isolate 3 256 14)
  | _ => 0
def bill10 (n : Nat) := pay 256 1 n < 2^(64*n+32) ∧ pay 256 (2^(64*n+32)) n = expected10 n
theorem checked10x0 : bill10 0 := by unfold bill10;decide +kernel
theorem checked10x1 : bill10 1 := by unfold bill10;decide +kernel
theorem checked10x2 : bill10 2 := by unfold bill10;decide +kernel
theorem checked10x3 : bill10 3 := by unfold bill10;decide +kernel
theorem checked10x4 : bill10 4 := by unfold bill10;decide +kernel
theorem checked10x5 : bill10 5 := by unfold bill10;decide +kernel
theorem checked10x6 : bill10 6 := by unfold bill10;decide +kernel
theorem checked10x7 : bill10 7 := by unfold bill10;decide +kernel
theorem checked10x8 : bill10 8 := by unfold bill10;decide +kernel
theorem checked10x9 : bill10 9 := by unfold bill10;decide +kernel
theorem checked10x10 : bill10 10 := by unfold bill10;decide +kernel
theorem checked10x11 : bill10 11 := by unfold bill10;decide +kernel
theorem checked10x12 : bill10 12 := by unfold bill10;decide +kernel
theorem checked10x13 : bill10 13 := by unfold bill10;decide +kernel
theorem checked10x14 : bill10 14 := by unfold bill10;decide +kernel
#print axioms checked10x14
def expected11 : Nat → Nat
  | 0 => eval% (RadiusMini.Propose.isolate 3 160 0)
  | 1 => eval% (RadiusMini.Propose.isolate 3 160 1)
  | 2 => eval% (RadiusMini.Propose.isolate 3 160 2)
  | 3 => eval% (RadiusMini.Propose.isolate 3 160 3)
  | 4 => eval% (RadiusMini.Propose.isolate 3 160 4)
  | 5 => eval% (RadiusMini.Propose.isolate 3 160 5)
  | 6 => eval% (RadiusMini.Propose.isolate 3 160 6)
  | 7 => eval% (RadiusMini.Propose.isolate 3 160 7)
  | 8 => eval% (RadiusMini.Propose.isolate 3 160 8)
  | 9 => eval% (RadiusMini.Propose.isolate 3 160 9)
  | 10 => eval% (RadiusMini.Propose.isolate 3 160 10)
  | 11 => eval% (RadiusMini.Propose.isolate 3 160 11)
  | 12 => eval% (RadiusMini.Propose.isolate 3 160 12)
  | 13 => eval% (RadiusMini.Propose.isolate 3 160 13)
  | 14 => eval% (RadiusMini.Propose.isolate 3 160 14)
  | _ => 0
def bill11 (n : Nat) := pay 160 1 n < 2^(64*n+32) ∧ pay 160 (2^(64*n+32)) n = expected11 n
theorem checked11x0 : bill11 0 := by unfold bill11;decide +kernel
theorem checked11x1 : bill11 1 := by unfold bill11;decide +kernel
theorem checked11x2 : bill11 2 := by unfold bill11;decide +kernel
theorem checked11x3 : bill11 3 := by unfold bill11;decide +kernel
theorem checked11x4 : bill11 4 := by unfold bill11;decide +kernel
theorem checked11x5 : bill11 5 := by unfold bill11;decide +kernel
theorem checked11x6 : bill11 6 := by unfold bill11;decide +kernel
theorem checked11x7 : bill11 7 := by unfold bill11;decide +kernel
theorem checked11x8 : bill11 8 := by unfold bill11;decide +kernel
theorem checked11x9 : bill11 9 := by unfold bill11;decide +kernel
theorem checked11x10 : bill11 10 := by unfold bill11;decide +kernel
theorem checked11x11 : bill11 11 := by unfold bill11;decide +kernel
theorem checked11x12 : bill11 12 := by unfold bill11;decide +kernel
theorem checked11x13 : bill11 13 := by unfold bill11;decide +kernel
theorem checked11x14 : bill11 14 := by unfold bill11;decide +kernel
#print axioms checked11x14
#print axioms checked10x0
#print axioms checked10x1
#print axioms checked10x2
#print axioms checked10x3
#print axioms checked10x4
#print axioms checked10x5
#print axioms checked10x6
#print axioms checked10x7
#print axioms checked10x8
#print axioms checked10x9
#print axioms checked10x10
#print axioms checked10x11
#print axioms checked10x12
#print axioms checked10x13
#print axioms checked11x0
#print axioms checked11x1
#print axioms checked11x2
#print axioms checked11x3
#print axioms checked11x4
#print axioms checked11x5
#print axioms checked11x6
#print axioms checked11x7
#print axioms checked11x8
#print axioms checked11x9
#print axioms checked11x10
#print axioms checked11x11
#print axioms checked11x12
#print axioms checked11x13
