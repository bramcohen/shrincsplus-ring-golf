import Alias29RingSweep
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

abbrev go.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r8 := (.bin .add (.reg .x8) (.c 0xfffffffffffffff8#64)), r9 := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64)), r19 := (.c 0xb8020#64), r20 := (.c 0xa8000#64), r30 := (.c 0x25c0#64) }, [], []⟩, (.c 0x2f8c#64), .endOfCode, 8, 8⟩
theorem go : (symRun {} (part 55 8) (pc 55) 60) = some go.res := by rfl
abbrev countSites.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x10) (.c 0x118#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add e1 (.reg .x9))
  let e3 : E := (.bin .add e2 (.c 1#64))
  let e4 : E := (.bin .sll (.c 1#64) e3)
  ⟨⟨{ RegFile.init with r21 := e4, r22 := (.c 1#64) }, [], [.valid ⟨(some (.reg .x10)), 0x118#64⟩ 8]⟩, (.ite .ltu e4 (.reg .x23) (.c 0x2fa8#64) (.c 0x2fa4#64)), .branch, 6, 6⟩
theorem countSites : (symRun {} (part 63 6) (pc 63) 60) = some countSites.res := by rfl
abbrev limitSites.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.reg .x23) }, [], []⟩, (.c 0x2fa8#64), .endOfCode, 1, 1⟩
theorem limitSites : (symRun {} (part 69 1) (pc 69) 60) = some limitSites.res := by rfl
abbrev configure.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x8))
  let e1 : E := (.un (.ld .hu 2) e0)
  let e2 : E := (.bin .sll (.reg .x9) (.c 26#64))
  ⟨⟨{ RegFile.init with r6 := (.c 45#64), r22 := (.c 0#64), r24 := (.bin .sll (.un (.ld .bu 5) e0) (.c 8#64)), r25 := e1, r27 := (.bin .add e2 (.c 0x100#64)), r29 := (.bin .add (.bin .add (.bin .add (.bin .sll e1 (.c 14#64)) e2) (.c 0x100#64)) (.bin .sll (.un (.ld .bu 6) e0) (.c 8#64))), r31 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x8)), 6#64⟩ 1, .valid ⟨(some (.reg .x8)), 2#64⟩ 2, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 5#64⟩ 1]⟩, (.ite .ne (.reg .x9) (.c 45#64) (.c 0x2ffc#64) (.c 0x2fe0#64)), .branch, 14, 14⟩
theorem configure : (symRun {} (part 70 14) (pc 70) 60) = some configure.res := by rfl
abbrev lastRow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x10) (.c 0x428#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .bu 6) e1)
  let e3 : E := (.bin .add e2 (.c 13#64))
  let e4 : E := (.bin .sll e3 (.c 8#64))
  let e5 : E := (.ld (.reg .x8))
  let e6 : E := (.un (.ld .hu 0) e5)
  ⟨⟨{ RegFile.init with r6 := e4, r26 := e6, r31 := (.bin .add (.bin .add (.bin .sll e6 (.c 14#64)) (.reg .x27)) e4) }, [], [.align8 (.reg .x10), .valid ⟨(some (.reg .x10)), 0x42e#64⟩ 1, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 2]⟩, (.c 0x2ffc#64), .endOfCode, 7, 7⟩
theorem lastRow : (symRun {} (part 84 7) (pc 84) 60) = some lastRow.res := by rfl
abbrev switchRow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x21) (.c 5#64))
  let e1 : E := (.bin .sub (.reg .x20) e0)
  let e2 : E := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e1, r8 := (.bin .add (.reg .x8) (.c 0xfffffffffffffff8#64)), r9 := e2, r19 := e1, r20 := (.reg .x19), r30 := (.bin .add (.reg .x30) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.ite .ge e2 (.c 0#64) (.c 0x2f8c#64) (.c 0x31f4#64)), .branch, 8, 8⟩
theorem switchRow : (symRun {} (part 209 8) (pc 209) 60) = some switchRow.res := by rfl
abbrev leave.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.reg .x19), r18 := (.ld (.bin .add (.reg .x10) (.c 0x110#64))), r21 := (.bin .srl (.reg .x21) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x10)), 0x110#64⟩ 8]⟩, (.c 0x3200#64), .endOfCode, 3, 3⟩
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
