import Alias29RingInvoke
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

open FieldTree.Sr Loop Hot
noncomputable section

def reserve (a : Word) : Prop :=
  a.toNat < 4096 ∨ 65536 ≤ a.toNat ∧ a.toNat < 424000 ∨ 0xde0000 ≤ a.toNat ∧ a.toNat < 0xfcfb00 ∨ 16736256 ≤ a.toNat

def resumeClob : List Reg := .x3 :: .x4 :: Startup.callerClob
structure Stable (s t : MachineState) : Prop where
  regs : RegsPreserved resumeClob s t
  mem : ∀ a : Word, reserve a → t.getMem a = s.getMem a

variable {s t w : MachineState}
theorem Stable.trans (a : Stable s t) (b : Stable t w) : Stable s w :=
  ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), fun q h => (b.mem q h).trans (a.mem q h)⟩
theorem Stable.mask (a : Stable s t) {b x : Nat} (l : Retry.Legal b x) :
    forbidden t (BitVec.ofNat 64 b) (BitVec.ofNat 64 x) =
    forbidden s (BitVec.ofNat 64 b) (BitVec.ofNat 64 x) := by
  have e := Retry.address b x l.range.1 l.range.2
  have m := a.mem (Retry.addr (BitVec.ofNat 64 b) (BitVec.ofNat 64 x)) (by
    refine Or.inr (Or.inl ?_)
    rw [e]
    unfold Retry.Legal at l
    omega)
  unfold forbidden
  unfold Retry.addr at m
  rw [m]
theorem Stable.masks (a : Stable s t) {f : Filter} (m : Matches s f) : Matches t f := by
  refine ⟨(a.regs _ (by decide)).trans m.1,(a.regs _ (by decide)).trans m.2.1,?_,?_⟩
  · intro r
    have e := a.mask (b:=393216) (x:=r.val) (.inl ⟨rfl,r.isLt⟩)
    exact (m.2.2.1 r).trans (congrArg (fun w => w != 0) e.symm)
  · intro r y
    have e := a.mask (b:=397312) (x:=512*r.val+y.val) (.inr ⟨rfl,by omega⟩)
    exact (m.2.2.2 r y).trans (congrArg (fun w => w != 0) e.symm)
theorem Stable.state (a : Stable s t) {q f n k i} (h : State q f n k i s) :
    State q f n k i t := by
  refine ⟨a.masks h.masks,?_,?_,(a.regs _ (by decide)).trans h.pointer,?_,(a.regs _ (by decide)).trans h.counter⟩
  · intro i hi
    rw [← h.data i hi]
    unfold MachineState.getByte
    rw [a.mem _ (Or.inr (Or.inr (Or.inr (by
      rw [alignToDword_toNat,BitVec.toNat_ofNat]
      rw [signLength] at hi
      omega))))]
  · exact (shiftQuery (u:=s) (fun q l => a.mem q (.inl l)) (a.regs _ (by decide)) (a.regs _ (by decide))).trans h.query
  · unfold Retry.Count
    rw [a.regs .x18 (by decide),a.regs .x19 (by decide),a.regs .x20 (by decide)]
    exact h.count
#print axioms Stable.state
end
end Alias29.Images.Ring
