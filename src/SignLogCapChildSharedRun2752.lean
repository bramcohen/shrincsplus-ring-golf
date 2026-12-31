import SignLogCapChildSharedWord2752
import SignLogCapChildRingTurn2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

def SharedRun (h : Hash) (s t : MachineState) (b o : Nat) :=
  ∀ g : Hash, Same h g → Charge g s t b o

theorem SharedRun.trans {c o : Nat} (a : SharedRun h s t b o) (z : SharedRun h t u c d) :
    SharedRun h s u (b+c) (o+d) := fun g e => (a g e).trans (z g e)

theorem SharedRun.weaken {o : Nat} (a : SharedRun h s t b o) (more : o ≤ d) :
    SharedRun h s t b d := fun g e => (a g e).weaken more

theorem SharedRun.steps (h : Hash) (run : Steps image s n n t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40) :
    SharedRun h s t 0 n := fun g _ => Charge.steps g run low high lim

theorem SharedRun.refl (h : Hash) (s : MachineState) : SharedRun h s s 0 0 :=
  fun _ _ => ⟨fun _ ok => .next ok,0,Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix.refl,le_rfl⟩

open Twin (path_write guard_write)

theorem commonTurn (h : Hash) (hp : s.pc = pc 193) (room : Room (s.getReg .x30)) :
    ∃ z, SharedRun h s z 0 10 ∧ Turn s z := by
  obtain ⟨u,i,a,li,pu,x⟩ := path_write hp room
  obtain ⟨v,j,d,lj,pv,y⟩ := guard_write pu
  let z := cmpLoop.res.toState v
  have e : Steps image v 1 1 z := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
  have hold : Hold s z := (x.toHold.trans y.toHold).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
  have run := SharedRun.steps h ((a.trans d).trans e) (by rw [hp]; decide)
    (by rw [hp]; decide) (by omega)
  refine ⟨z,run.weaken (by omega),hold,y.base.trans x.base,y.serial.trans x.serial,
    y.value.radix.trans x.value.radix,?_,u,v,x,y,rfl⟩
  change (if (v.getReg .x4).ult (v.getReg .x28) then pc 168 else pc 203) = _
  rw [y.base,x.base,y.serial,x.serial]

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
