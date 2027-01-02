import Alias29RingSweep
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open S
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

abbrev go.res : Result :=
  ⟨⟨{ RegFile.init with r3 := (zC 131), r8 := (zA (zR .x8) (zC 0xfffffffffffffff8)), r9 := (zA (zR .x9) (zC 0xffffffffffffffff)), r19 := (zC 0xb8020), r20 := (zC 0xa8000), r30 := (zC 0x25c0) }, [], []⟩, (zC 0x2f8c), .endOfCode, 8, 8⟩
theorem go : (symRun {} (part 55 8) (pc 55) 60) = some go.res := by rfl
abbrev countSites.res : Result :=
  let e0 := (zA (zR .x10) (zC 0x118))
  let e1 := (.ld e0)
  let e2 := (zA e1 (zR .x9))
  let e3 := (zA e2 (zC 1))
  let e4 := (zL (zC 1) e3)
  ⟨⟨{ RegFile.init with r21 := e4, r22 := (zC 1) }, [], [zV .x10 0x118]⟩, (.ite .ltu e4 (zR .x23) (zC 0x2fa8) (zC 0x2fa4)), .branch, 6, 6⟩
theorem countSites : (symRun {} (part 63 6) (pc 63) 60) = some countSites.res := by rfl
abbrev limitSites.res : Result :=
  ⟨⟨{ RegFile.init with r21 := (zR .x23) }, [], []⟩, (zC 0x2fa8), .endOfCode, 1, 1⟩
theorem limitSites : (symRun {} (part 69 1) (pc 69) 60) = some limitSites.res := by rfl
abbrev configure.res : Result :=
  let e0 := (.ld (zR .x8))
  let e1 := (.un (.ld .hu 2) e0)
  let e2 := (zL (zR .x9) (zC 26))
  ⟨⟨{ RegFile.init with r6 := (zC 45), r22 := (zC 0), r24 := (zL (.un (.ld .bu 5) e0) (zC 8)), r25 := e1, r27 := (zA e2 (zC 0x100)), r29 := (zA (zA (zA (zL e1 (zC 14)) e2) (zC 0x100)) (zL (.un (.ld .bu 6) e0) (zC 8))), r31 := (zC 0) }, [], [.valid (zM .x8 6) 1, .valid (zM .x8 2) 2, .align8 (zR .x8), .valid (zM .x8 5) 1]⟩, (.ite .ne (zR .x9) (zC 45) (zC 0x2ffc) (zC 0x2fe0)), .branch, 14, 14⟩
theorem configure : (symRun {} (part 70 14) (pc 70) 60) = some configure.res := by rfl
abbrev lastRow.res : Result :=
  let e0 := (zA (zR .x10) (zC 0x428))
  let e1 := (.ld e0)
  let e2 := (.un (.ld .bu 6) e1)
  let e3 := (zA e2 (zC 13))
  let e4 := (zL e3 (zC 8))
  let e5 := (.ld (zR .x8))
  let e6 := (.un (.ld .hu 0) e5)
  ⟨⟨{ RegFile.init with r6 := e4, r26 := e6, r31 := (zA (zA (zL e6 (zC 14)) (zR .x27)) e4) }, [], [.align8 (zR .x10), .valid (zM .x10 0x42e) 1, .align8 (zR .x8), .valid (zM .x8 0) 2]⟩, (zC 0x2ffc), .endOfCode, 7, 7⟩
theorem lastRow : (symRun {} (part 84 7) (pc 84) 60) = some lastRow.res := by rfl
abbrev switchRow.res : Result :=
  let e0 := (zL (zR .x21) (zC 5))
  let e1 := (zS (zR .x20) e0)
  let e2 := (zA (zR .x9) (zC 0xffffffffffffffff))
  ⟨⟨{ RegFile.init with r6 := e1, r8 := (zA (zR .x8) (zC 0xfffffffffffffff8)), r9 := e2, r19 := e1, r20 := (zR .x19), r30 := (zA (zR .x30) (zC 0xffffffffffffffe0)) }, [], []⟩, (.ite .ge e2 (zC 0) (zC 0x2f8c) (zC 0x31f4)), .branch, 8, 8⟩
theorem switchRow : (symRun {} (part 209 8) (pc 209) 60) = some switchRow.res := by rfl
abbrev leave.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (zR .x19), r18 := (.ld (zA (zR .x10) (zC 0x110))), r21 := (zG (zR .x21) (zC 1)) }, [], [zV .x10 0x110]⟩, (zC 0x3200), .endOfCode, 3, 3⟩
theorem leave : (symRun {} (part 217 3) (pc 217) 60) = some leave.res := by rfl

def width (h j : Nat) := min (2^(h+j+1)) 2049
def Height (h : Nat) := 4 ≤ h ∧ h ≤ 6
theorem widthPos (h j : Nat) : 0 < width h j := lt_min (by positivity) (by decide)
theorem widthMax (h j : Nat) : width h j ≤ 2049 := min_le_right _ _
theorem width_step (h j : Nat) : width h (j+1) = min (2*width h j) 2049 := by
  unfold width
  rw [show h+(j+1)+1 = h+j+1+1 by omega,pow_succ]
  omega

def sitePower (s : MachineState) : Word :=
  1#64 <<< ((s.getMem (s.getReg .x10 + 280#64) + s.getReg .x9 + 1#64).toNat % 64)
theorem count (s : MachineState) {h j : Nat} (hh : Height h) (hj : j < 46)
    (hp : s.pc = pc 63) (p : s.getReg .x10 = 4096#64) (q : s.getReg .x9 = BitVec.ofNat 64 j)
    (w : s.getReg .x23 = 2049#64) (h0 : s.getMem 4376#64 = BitVec.ofNat 64 h) :
    ∃ t k, Steps Sign.image s k k t ∧ k ≤ 7 ∧ t.pc = pc 70 ∧
      t.getReg .x21 = BitVec.ofNat 64 (width h j) ∧ RegsPreserved [.x21,.x22] s t ∧ t.mem = s.mem := by
  have e := run 63 6 countSites (by decide) s hp (by simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, countSites.res, and_true, true_and];rw [p];decide)
  have a : (countSites.res.toState s).pc = if (sitePower s).ult (s.getReg .x23) then pc 70 else pc 69 := rfl
  have y : (countSites.res.toState s).getReg .x21 = sitePower s := rfl
  have b : h+j+1 < 64 := by unfold Height at hh;omega
  have lt : 2^(h+j+1) < 2^64 := Nat.pow_lt_pow_right (by decide) b
  have c : sitePower s = BitVec.ofNat 64 (2^(h+j+1)) := by
    have sum : (s.getMem (s.getReg .x10 + 280#64) + s.getReg .x9 + 1#64).toNat%64 = h+j+1 := by
      rw [p,show 4096#64 + 280#64 = 4376#64 from rfl,h0,q,BitVec.toNat_add,BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat];omega
    rw [sitePower,sum]
    exact (Tree.shl_ofNat 1 _).trans (by rw [one_mul])
  simp only [c,w,BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,show 2049%2^64 = 2049 from rfl,decide_eq_true_eq] at a
  by_cases v : 2^(h+j+1) < 2049
  · rw [if_pos v] at a
    refine ⟨_,_,e,by decide,a,?_,SymState.regsPreserved rfl _ _,rfl⟩
    rw [y,c,width,min_eq_left v.le]
  · rw [if_neg v] at a
    have e' := run 69 1 limitSites (by decide) _ a trivial
    refine ⟨_,_,e.trans e',by decide,rfl,?_,?_,rfl⟩
    · rw [width,min_eq_right (le_of_not_gt v)]
      exact w
    · intro z hz
      cases z <;> first | exact False.elim (hz (by decide)) | rfl
#print axioms count
end Alias29.Images.Ring
