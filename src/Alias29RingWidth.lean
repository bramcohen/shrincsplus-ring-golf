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

abbrev go.res : Result := eval% ((symRun {} (part 55 8) (pc 55) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem go : (symRun {} (part 55 8) (pc 55) 60) = some go.res := Eq.refl (some go.res)
#print axioms go
abbrev countSites.res : Result := eval% ((symRun {} (part 63 6) (pc 63) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem countSites : (symRun {} (part 63 6) (pc 63) 60) = some countSites.res := Eq.refl (some countSites.res)
#print axioms countSites
abbrev limitSites.res : Result := eval% ((symRun {} (part 69 1) (pc 69) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem limitSites : (symRun {} (part 69 1) (pc 69) 60) = some limitSites.res := Eq.refl (some limitSites.res)
#print axioms limitSites
abbrev configure.res : Result := eval% ((symRun {} (part 70 14) (pc 70) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem configure : (symRun {} (part 70 14) (pc 70) 60) = some configure.res := Eq.refl (some configure.res)
#print axioms configure
abbrev lastRow.res : Result := eval% ((symRun {} (part 84 7) (pc 84) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem lastRow : (symRun {} (part 84 7) (pc 84) 60) = some lastRow.res := Eq.refl (some lastRow.res)
#print axioms lastRow
abbrev switchRow.res : Result := eval% ((symRun {} (part 209 8) (pc 209) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem switchRow : (symRun {} (part 209 8) (pc 209) 60) = some switchRow.res := Eq.refl (some switchRow.res)
#print axioms switchRow
abbrev leave.res : Result := eval% ((symRun {} (part 217 3) (pc 217) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem leave : (symRun {} (part 217 3) (pc 217) 60) = some leave.res := Eq.refl (some leave.res)
#print axioms leave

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
  have e := run 63 6 countSites (by decide) s hp (by simp only [Result.toState_getMem,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval, Result.toState_getReg,RegFile.get,memEval,countSites.res,and_true,true_and];rw [p];decide)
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
