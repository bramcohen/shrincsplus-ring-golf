import SignLogCapChildRingMarks2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open Twin (Value Marked path_write guard_write)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)

structure Turn (s z : MachineState) : Prop extends Hold s z where
  base : z.getReg .x4 = s.getReg .x4
  serial : z.getReg .x28 = s.getReg .x28
  rad : z.getReg .x3 = s.getReg .x3
  next : z.pc = if (s.getReg .x4).ult (s.getReg .x28) then pc 168 else pc 203
  changes : ∃ u v, Twin.Marked s u (s.getReg .x30) (s.getReg .x29) ∧
    Twin.Marked u v 8192 (u.getReg .x31) ∧ z.mem = v.mem

theorem turn (h : Hash) (hp : s.pc = pc 193) (room : Room (s.getReg .x30)) :
    ∃ z, Charge h s z 0 10 ∧ Turn s z := by
  obtain ⟨u,i,a,li,pu,x⟩ := path_write hp room
  obtain ⟨v,j,d,lj,pv,y⟩ := guard_write pu
  let z := cmpLoop.res.toState v
  have e : Steps image v 1 1 z := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
  have hold : Hold s z := (x.toHold.trans y.toHold).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
  have run : Charge h s z 0 10 :=
    (Charge.steps h ((a.trans d).trans e) (by rw [hp]; decide)
      (by rw [hp]; decide) (by omega)).weaken (by omega)
  refine ⟨z,run,hold,y.base.trans x.base,y.serial.trans x.serial,
    y.value.radix.trans x.value.radix,?_,u,v,x,y,rfl⟩
  change (if (v.getReg .x4).ult (v.getReg .x28) then pc 168 else pc 203) = _
  rw [y.base,x.base,y.serial,x.serial]

theorem Turn.records (out : Turn s t) (hj : j ≤ 45) (ptr : s.getReg .x30 = slot j)
    (wide : Fits s 135) (narrow : s.getReg .x28 = s.getReg .x29 → Fits s 131) :
    Preserved s t ∧ (s.getReg .x28 = s.getReg .x29 → Stored t (j+1)) ∧
      (s.getReg .x28 = s.getReg .x31 → Stored t 0) := by
  obtain ⟨u,v,x,y,mem⟩ := out.changes
  rw [ptr,slot_dest] at x
  have a : Fits u (radix 0) := by
    unfold Fits
    rw [x.value.low,x.value.mid,x.value.high]
    exact wide
  have b : s.getReg .x28 = s.getReg .x29 → Fits s (radix (j+1)) := by
    simpa only [radix,Nat.succ_ne_zero,if_false] using narrow
  have f := kept x (by omega) b
  have g := kept (j := 0) y (by decide) (fun _ => a)
  have z : Preserved v t := offRecords (fun _ _ _ => by rw [MachineState.getMem,mem]; rfl)
  refine ⟨(f.trans g).trans z,fun yes => z _ (by omega) (g _ (by omega) (hit x yes (b yes))),?_⟩
  intro yes
  exact z _ (by decide) (hit (j := 0) y
    (x.serial.trans (yes.trans (x.reg .x31 (by decide)).symm)) a)

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
