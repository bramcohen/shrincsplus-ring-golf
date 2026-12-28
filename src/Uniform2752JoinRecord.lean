import Uniform2752JoinBand
import Uniform2752JoinScan

/-! Promote a fresh matched receipt to an extended physical list.
This keeps the old labels in addition to the value and flag words. -/

namespace Alias29.U2752.JoinBand
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (Value node node_inj decode)
open TopHash (start slot)
open HT3.Matched (Table old equal)
open TopBatch (w)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

variable {s t : MachineState} {a m : Nat} {value : Body → Value} {A : List Body} {x : Body}

theorem Stored.prior (h : Stored s a m value A) (base : start s = w a)
    (i : Nat) (hi : i < A.length) : Entry s (old s i) m (value A[i]) := by
  rw [old,base,show w a+BitVec.ofNat 64 (32*i) = w (a+32*i) from bv_ofNat_add _ _]
  exact h i hi

theorem Stored.push (h : Stored s a m value A) (base : start s = w a)
    (endEq : slot s = w (a+32*A.length)) (table : Table s A.length m)
    (keep : JoinExtend.Kept s t) (next : Entry t (slot s) m (value x)) :
    Stored t a m value (A ++ [x]) := by
  intro i hi
  by_cases lt : i < A.length
  · have addr : old s i = w (a+32*i) := by rw [old,base];exact bv_ofNat_add _ _
    have mem := JoinExtend.old_cell table keep lt
    have zero := mem 0#64 (by decide)
    rw [BitVec.add_zero] at zero
    have prev := h.prior base i lt
    rw [← addr,List.getElem_append_left lt]
    constructor
    · rw [JoinWrite.At,zero,mem 8 (by decide)]
      exact prev.value
    · rw [mem 24 (by decide)];exact prev.label
    · rw [mem 24 (by decide)];exact prev.flag
  · simp only [List.length_append,List.length_singleton] at hi
    have last : i = A.length := by omega
    subst i
    rw [← endEq,List.getElem_append_right le_rfl]
    simpa only [Nat.sub_self,List.getElem_cons_zero] using next

theorem Stored.write {b : Word} {r j : Nat} {T : Tree} {ans : BitVec 256}
    (h : Stored s a m value A) (base : start s = w a)
    (endEq : slot s = w (a+32*A.length)) (table : Table s A.length m)
    (inner : j < leaves T.layer) (eq : decode T j ans = value x)
    (unique : ((A ++ [x]).map value).Nodup)
    (ins : OwnerMatched.Inserted b r s t ans A.length m)
    (keep : (∀ i < A.length, ¬ equal s ans i) → JoinExtend.Kept s t) :
    Stored t a m value (A ++ [x]) ∧ t.getReg .x26 = s.getReg .x26 := by
  have prior := fun i hi => (h.prior base i hi).value
  have no (i : Nat) (hi : i < A.length) : ¬ equal s ans i := by
    intro hit
    apply Uniform2752.JoinWords.fresh unique i hi
    apply node_inj
    have e := prior i hi
    unfold JoinWrite.At at e
    rw [← eq,JoinWrite.encoded inner,e,hit.1,hit.2]
  have clean := JoinWrite.clear inner prior eq unique ins.twins
  have out := JoinWrite.stored inner ins.record
  rw [eq] at out
  exact ⟨h.push base endEq table (keep no) ⟨out.1,out.2,clean.2⟩,clean.1⟩

#print axioms Stored.write
end Alias29.U2752.JoinBand
