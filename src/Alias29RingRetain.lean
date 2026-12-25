import Alias29RingGuard
import Alias29RingFinish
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

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}


def intact (a : Word) :=
  reserve a ∨ 4192 ≤ a.toNat ∧ a.toNat < 4704 ∨ 4880 ≤ a.toNat ∧ a.toNat < 5184 ∨
  5552 ≤ a.toNat ∧ a.toNat < 6720 ∨ 0x6400 ≤ a.toNat ∧ a.toNat < 0x6728

theorem unchanged {w l : MachineState} {r b} (h : Start P q s n k i x t) (g : Conditions seed P)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g.input p) u z d) (f : Found x y u w r b)
    (j : Restored x v w l r) (a : Word) (ha : intact a) : l.getMem a = v.getMem a := by
  have vp := g.advance (entryGuard h g) (preStable h g p)
  have h1 := g.lower v vp
  have h2 := g.upper v vp
  have h3 := (fit x).2
  have hu : (u.getReg .x2).toNat = (v.getReg .x2).toNat - 80 := by
    rw [spBelow (entryConditions h g.input p).sp e.call.sp,bv_ofNat_toNat_of_lt (by unfold below;omega)]
    rfl
  have h4 : 0xa8000 ≤ heap (height x) ∧ heap (height x)+64*tip0 (height x) ≤ MS_STATE := by
    have h5 := (fit x).1
    generalize height x = k at h5 h3 ⊢
    interval_cases k <;> decide
  unfold MS_STATE at h4
  unfold intact reserve at ha
  refine (j.mem _ ?_).trans ((f.ret.2.2 _ ?_).trans (e.frame _ ?_))
  · simp only [exitRange,mnodeA,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · simp only [frameSearch,uMem,Pre.ADDR_UB,stk,List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,MS_TAB_END,MS_STATE]
    omega
  · simp only [regions,stk,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem afterStable {w l : MachineState} {r b} (h : Start P q s n k i x t) (g : Conditions seed P)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g.input p) u z d) (f : Found x y u w r b)
    (j : Restored x v w l r) : Stable t l :=
  (preStable h g p).trans ⟨j.regs,fun a ha => unchanged h g p e f j a (.inl ha)⟩

theorem stepStable (s : MachineState) : Stable s (treeEntry s) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro r h
  cases r <;> first | rfl | exact (h (by decide)).elim

#print axioms afterStable
end
end Alias29.Images.Ring
