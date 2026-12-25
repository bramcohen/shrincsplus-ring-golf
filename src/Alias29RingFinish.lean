import Alias29RingExit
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

open Digest FieldTree.Sr FieldTree.Sr.Path
noncomputable section
variable {s t u : MachineState} {x : Accepted} {y : List Nat × Node} {r : ResultPair}


structure Restored (x : Accepted) (s t v : MachineState) (r : ResultPair) : Prop where
  pcRet : v.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved resumeClob s v
  mem : MemEqOutside (exitRange x) t v
  value : Selected x v r

theorem Selected.keep {v : MachineState} (h : Selected x u r) (g : RegsPreserved backR u v)
    (m : ∀ a,v.getMem a = u.getMem a) : Selected x v r := by
  cases r with
  | none => exact (g _ (by decide)).trans h
  | some p =>
    obtain ⟨a,b,c,d,f⟩ := h
    exact ⟨(g _ (by decide)).trans a,
      ⟨(g _ (by decide)).trans b.1,(g _ (by decide)).trans b.2.1,(g _ (by decide)).trans b.2.2⟩,
      ⟨(g _ (by decide)).trans c.1,(g _ (by decide)).trans c.2.1,(g _ (by decide)).trans c.2.2⟩,
      (m _).trans d,fun j hj => sameNode m (f j hj)⟩

theorem finish (sp : StackMS s 112) (a : Returned x y s t r) (j : Jump x s t u r) :
    ∃ v, Steps Sign.image u 12 12 v ∧ Restored x s t v r := by
  obtain ⟨al,lo,hi⟩ := sp
  unfold MS_TAB_END at lo
  have eq : below s + 80 = (s.getReg .x2).toNat := by unfold below;omega
  have g : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u := a.regs.trans j.regs (by decide) (by decide)
  have b : ∀ q ∈ saves (below s) s, u.getMem (BitVec.ofNat 64 q.1) = q.2 := by
    intro q hq
    have e := savedBounds s _ q hq
    have h := (fit x).2
    unfold MEMORY_BYTES at hi
    refine (j.mem _ ?_).trans (a.back q hq)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [exitRange,mnodeA,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  obtain ⟨v,d,h,rr,m,r'⟩ := runX u j.toPC _ s eq (by omega) (by omega)
    ((j.regs _ (by decide)).trans a.sp) j.out b g
  exact ⟨_,d,h,rr,fun a ha => (m a).trans (j.mem a ha),j.value.keep r' m⟩

theorem tail (sp : StackMS s 112) (a : Returned x y s t r) :
    ∃ v n, n ≤ 102 ∧ Steps Sign.image t n n v ∧ Restored x s t v r := by
  cases r with
  | none =>
    obtain ⟨u,g,j⟩ := jumpNone a
    obtain ⟨w,d,h⟩ := finish sp a j
    exact ⟨_,_,by decide,g.trans d,h⟩
  | some p =>
    obtain ⟨u,g,j⟩ := jumpSome p.1 p.2 a
    obtain ⟨w,d,h⟩ := finish sp a j
    exact ⟨_,_,by have := (fit x).2;omega,g.trans d,h⟩
#print axioms tail
end
end Alias29.Images.Ring
