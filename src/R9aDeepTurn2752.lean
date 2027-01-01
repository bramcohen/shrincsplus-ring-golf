import R9aDeepCalls2752

/-! See R9aDeep2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

def HighKeep (s t u v : MachineState) :=
  ∀ a : Word, 9696 ≤ a.toNat → Agree s t a → Agree u v a

theorem HighKeep.trans {y z : MachineState} (l : HighKeep s t u v)
    (r : HighKeep u v y z) : HighKeep s t y z :=
  fun a ha e => r a ha (l a ha e)

theorem highKeep (k : Retain s t u v) : HighKeep s t u v :=
  fun a ha => k a (by omega)

def LowSlot (s : MachineState) :=
  Room (s.getReg .x30) ∧ (s.getReg .x30).toNat+24 ≤ 9696

theorem lowSlot (r : Site d j i n s) (hj : j ≤ 45) : LowSlot s := by
  refine ⟨path_room r hj,?_⟩
  rw [r.path,slot,w,BitVec.toNat_ofNat]
  omega

theorem LowSlot.move (p : LowSlot s) (r : Hold s t) : LowSlot t := by
  unfold LowSlot
  rw [r.reg .x30 (by decide)]
  exact p

theorem marked_high {p tag a : Word} (m : Marked s u p tag)
    (lo : p.toNat+24 ≤ 9696) (ha : 9696 ≤ a.toNat) : u.getMem a = s.getMem a := by
  have avoid (k : Word) (hk : k.toNat ≤ 16) : a ≠ p+k := by
    rintro rfl
    rw [BitVec.toNat_add] at ha
    omega
  rw [m.memory,painted,if_neg (avoid 16 (by decide)),if_neg (avoid 8 (by decide)),
    if_neg (avoid 0 (by decide)),ite_self]

theorem turn_high (p : LowSlot s) (l : Turn s u) {a : Word} (ha : 9696 ≤ a.toNat) :
    u.getMem a = s.getMem a := by
  obtain ⟨i,j,x,y,_,e⟩ := l.changes
  exact (congrFun e a).trans ((marked_high y (by decide) ha).trans (marked_high x p.2 ha))

structure Running (s t : MachineState) : Prop where
  common : Fixed s t
  value : Value s t
  base : t.getReg .x4 = s.getReg .x4
  serial : t.getReg .x28 = s.getReg .x28

theorem Running.move (cur : Running s t) (l : Hold s u) (r : Hold t v)
    (value : Value u v) (base : v.getReg .x4 = u.getReg .x4)
    (serial : v.getReg .x28 = u.getReg .x28) : Running u v :=
  ⟨cur.common.move l.mem r.mem,value,base,serial⟩

theorem Running.step (cur : Running s t) (ls : LowSlot s) (rs : LowSlot t)
    (l : Turn s u) (r : Turn t v) : Running u v ∧ HighKeep s t u v := by
  obtain ⟨i,j,x,y,z,_⟩ := l.changes
  obtain ⟨k,m,f,g,q,_⟩ := r.changes
  have data := ((cur.value.through x.value f.value).through y.value g.value).through z q
  exact ⟨cur.move l.toHold r.toHold data (r.base.trans (cur.base.trans l.base.symm))
    (r.serial.trans (cur.serial.trans l.serial.symm)),
    fun a ha e => (turn_high rs r ha).trans (Eq.trans e (turn_high ls l ha).symm)⟩

#print axioms HighKeep.trans
#print axioms highKeep
#print axioms lowSlot
#print axioms LowSlot.move
#print axioms marked_high
#print axioms turn_high
#print axioms Running.move
#print axioms Running.step
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
