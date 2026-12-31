import SignLogRingTwinMarks2752
import SignLogRingTwinCalls2752

/-! One matched write extends the equal part of memory.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

structure Current (s t : MachineState) : Prop where
  common : Common s t
  value : Value s t
  base : t.getReg .x4 = s.getReg .x4
  serial : t.getReg .x28 = s.getReg .x28
  pointer : t.getReg .x30 = s.getReg .x30
  want : t.getReg .x29 = s.getReg .x29
  guard : t.getReg .x31 = s.getReg .x31

def Lane (p a : Word) := a = p+0 ∨ a = p+8 ∨ a = p+16
def Agree (s t : MachineState) (a : Word) := t.getMem a = s.getMem a
def Retain (s t u v : MachineState) :=
  ∀ a : Word, 4192 ≤ a.toNat → Agree s t a → Agree u v a

variable {s t u v y z : MachineState} {p q a b : Word}

theorem Retain.trans (left : Retain s t u v) (right : Retain u v y z) : Retain s t y z :=
  fun x hx eq => right x hx (left x hx eq)

theorem Value.through (old : Value s t) (l : Value s u) (r : Value t v) : Value u v :=
  ⟨r.low.trans (old.low.trans l.low.symm),r.mid.trans (old.mid.trans l.mid.symm),
   r.high.trans (old.high.trans l.high.symm),r.radix.trans (old.radix.trans l.radix.symm)⟩

theorem Current.move (cur : Current s t) (l : Hold s u) (r : Hold t v)
    (value : Value u v) (base : v.getReg .x4 = u.getReg .x4)
    (serial : v.getReg .x28 = u.getReg .x28) : Current u v :=
  ⟨cur.common.move l.mem r.mem,value,base,serial,
    (r.reg .x30 (by decide)).trans (cur.pointer.trans (l.reg .x30 (by decide)).symm),
    (r.reg .x29 (by decide)).trans (cur.want.trans (l.reg .x29 (by decide)).symm),
    (r.reg .x31 (by decide)).trans (cur.guard.trans (l.reg .x31 (by decide)).symm)⟩

theorem Current.marked (cur : Current s t) (l : Marked s u p a) (r : Marked t v q b) :
    Current u v :=
  cur.move l.toHold r.toHold (cur.value.through l.value r.value)
    (r.base.trans (cur.base.trans l.base.symm)) (r.serial.trans (cur.serial.trans l.serial.symm))

theorem Current.write (cur : Current s t) (l : Marked s u p a) (r : Marked t v q b)
    (dest : q = p) (tag : b = a) :
    Retain s t u v ∧ (s.getReg .x28 = a → ∀ x, Lane p x → Agree u v x) := by
  subst q b
  constructor
  · intro x _ old
    unfold Agree at old ⊢
    rw [l.memory,r.memory,cur.serial,painted,painted,cur.value.high,cur.value.mid,cur.value.low,old]
  · intro hit x lane
    unfold Agree
    rw [l.memory,r.memory,cur.serial,if_pos hit,if_pos hit,painted,painted,
      cur.value.high,cur.value.mid,cur.value.low]
    unfold Lane at lane
    split_ifs <;> first | rfl | tauto

theorem Lane.large (slot : Room p) (lane : Lane p a) : 4192 ≤ a.toNat := by
  unfold Room at slot
  rcases lane with rfl|rfl|rfl <;>
    simp only [BitVec.toNat_add,show (0 : Word).toNat = 0 by rfl,
      show (8 : Word).toNat = 8 by rfl,show (16 : Word).toNat = 16 by rfl] <;> omega

#print axioms Retain.trans
#print axioms Value.through
#print axioms Current.move
#print axioms Current.marked
#print axioms Current.write
#print axioms Lane.large
end Alias29.U2752.Signer.Scan.RingRows.Twin
