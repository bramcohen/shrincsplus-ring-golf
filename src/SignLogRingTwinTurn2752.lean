import SignLogRingTwinFrame2752

/-! Test both optional writes and compare the next PC at the same
serial on the two runs. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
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

#print axioms turn
#print axioms Current.turn_pair
end Alias29.U2752.Signer.Scan.RingRows.Twin
