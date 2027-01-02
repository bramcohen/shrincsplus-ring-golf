import SignLogRingTwinMarks2752
import SignLogRingTwinCalls2752
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
section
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

structure Turn (s z : MachineState) : Prop extends Hold s z where
  base : z.getReg .x4 = s.getReg .x4
  serial : z.getReg .x28 = s.getReg .x28
  next : z.pc = if (s.getReg .x4).ult (s.getReg .x28) then pc 168 else pc 203
  changes : ∃ u v, Marked s u (s.getReg .x30) (s.getReg .x29) ∧
    Marked u v 8192 (u.getReg .x31) ∧ Value v z ∧ z.mem = v.mem

variable {s t u v : MachineState}

theorem turn (h : Hash) (hp : s.pc = pc 193) (slot : Room (s.getReg .x30)) :
    ∃ z, Charge h s z 0 10 ∧ Turn s z := by
  obtain ⟨u,i,a,li,pu,x⟩ := path_write hp slot
  obtain ⟨v,j,d,lj,pv,y⟩ := guard_write pu
  let z := cmpLoop.res.toState v
  have e : Steps image v 1 1 z := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
  have hold : Hold s z := (x.toHold.trans y.toHold).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
  have run : Charge h s z 0 10 :=
    (Charge.steps h ((a.trans d).trans e) (by rw [hp]; decide)
      (by rw [hp]; decide) (by omega)).weaken (by omega)
  refine ⟨z,run,hold,y.base.trans x.base,y.serial.trans x.serial,?_,u,v,x,y,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  change (if (v.getReg .x4).ult (v.getReg .x28) then pc 168 else pc 203) = _
  rw [y.base,x.base,y.serial,x.serial]

theorem Current.turn_pair (cur : Current s t) (slot : Room (s.getReg .x30)) (l : Turn s u) (r : Turn t v) :
    Current u v ∧ Retain s t u v ∧
    (s.getReg .x28 = s.getReg .x29 → ∀ a, Lane (s.getReg .x30) a → Agree u v a) ∧
    (s.getReg .x28 = s.getReg .x31 → ∀ a, Lane 8192 a → Agree u v a) := by
  obtain ⟨i,j,x,y,z,m⟩ := l.changes
  obtain ⟨k,n,f,g,q,b⟩ := r.changes
  have first := cur.marked x f
  have second := first.marked y g
  obtain ⟨p,save⟩ := cur.write x f cur.pointer cur.want
  obtain ⟨w,guard⟩ := first.write y g rfl first.guard
  have last (a : Word) (old : Agree j n a) : Agree u v a :=
    (congrFun b a).trans (Eq.trans old (congrFun m a).symm)
  refine ⟨cur.move l.toHold r.toHold (second.value.through z q)
    (r.base.trans (cur.base.trans l.base.symm)) (r.serial.trans (cur.serial.trans l.serial.symm)),
    fun a ha old => last a ((p.trans w) a ha old),?_,?_⟩
  · intro hit a lane
    exact last a (w a (lane.large slot) (save hit a lane))
  · intro hit a lane
    exact last a (guard (x.serial.trans (hit.trans (x.reg .x31 (by decide)).symm)) a lane)
end
end Alias29.U2752.Signer.Scan.RingRows.Twin
