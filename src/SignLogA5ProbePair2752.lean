import SignLogA5MenuProbe2752

/-! Synchronized hit decisions and the first cold side.
See SignLogA5MenuProbe2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Stores.Cached
open Attached.Route (height)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u v a b : MachineState} {i : ℕ} {g : Args}

theorem StableWords.trans (l : StableWords s t) (r : StableWords t u) : StableWords s u :=
  ⟨fun q hq => (r.region q hq).trans (l.region q hq),r.pos.trans l.pos,
    r.pad.trans l.pad,r.count.trans l.count⟩

namespace Probe

theorem paired (h : Hash) (p : Place) (valid : Valid g) (hi : i < 2)
    (l : s.pc = 0x6e00) (r : t.pc = 0x6e00) (left : Side g i s) (right : Side g i t)
    (same : Stores.Menu.High s t) (hit : Hit g t i ↔ Hit g s i) :
    ∃ u v, OwnerWalk h p s t u v 12 ∧ Tested g i s u ∧ Tested g i t v ∧
      v.pc = u.pc ∧ v.getReg .x31 = u.getReg .x31 ∧ v.getReg .x8 = u.getReg .x8 := by
  obtain ⟨u,run,first⟩ := test l valid left hi
  obtain ⟨v,run',second⟩ := test r valid right hi
  obtain ⟨key,half⟩ := commonHalf same valid hi
  have eq : v.pc = u.pc := by
    rw [second.pc,first.pc,target,target]
    unfold Hit at hit
    have flag := not_congr hit
    simp only [ne_eq,not_not] at flag
    simp only [flag]
  have out : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [first.pc,target]
    split <;> decide
  exact ⟨u,v,measured h p (first.heap valid hi).stable (second.heap valid hi).stable
    run run' out eq,first,second,eq,second.half.trans (half.trans first.half.symm),
    by rw [first.index,second.index,key]⟩

theorem pairedAdvance (h : Hash) (p : Place) (hi : i < 2)
    (l : s.pc = 0x6f50) (r : t.pc = 0x6f50) (left : Side g i s) (right : Side g i t) :
    ∃ u v, OwnerWalk h p s t u v 4 ∧ u.pc = (if i = 0 then 0x6e00 else 0x6f60) ∧
      v.pc = u.pc ∧ Side g (i+1) u ∧ Side g (i+1) v ∧ u.mem = s.mem ∧ v.mem = t.mem ∧
      WalkRegs s u ∧ WalkRegs t v := by
  obtain ⟨u,run,pc,side,mem,reg⟩ := advanceSide l left hi
  obtain ⟨v,run',pc',side',mem',reg'⟩ := advanceSide r right hi
  have x : HeapOnly s u := fun q _ => congrFun mem q
  have y : HeapOnly t v := fun q _ => congrFun mem' q
  have eq := pc'.trans pc.symm
  exact ⟨u,v,measured h p x.stable y.stable run run' (by rw [pc]; split <;> decide) eq,
    pc,eq,side,side',mem,mem',reg,reg'⟩

open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt)
variable {d : Height}

structure Cold (d : Height) (s t : MachineState) : Prop where
  pc : t.pc = 0x6e30
  half : t.getReg .x31 = ptr (firstArgs d s) s 0
  index : t.getReg .x8 = (s.getByte ((firstArgs d s).table 0)).zeroExtend 64
  regs : WalkRegs s t
  stable : StableWords s t
  path : ∃ w, Setup s w d.tip (Stores.Owner.Heap.baseAt d.count) (beginAt s d.count) 0 ∧
    Tested (firstArgs d s) 0 w t

theorem cold (e : ColdMenu d s) :
    ∃ t, Steps image s 41 44 t ∧ Cold d s t := by
  obtain ⟨w,first,init⟩ := setup e.entry
  have valid : Valid (firstArgs d s) := e.entry.valid
  obtain ⟨t,second,probe⟩ := test init.pc valid init.side (by decide)
  have no := e.miss 0 (by decide)
  have zero : s.getMem (ptr (firstArgs d s) s 0 + 56) = 0 := by
    by_contra ne
    exact no ne
  have dest : t.pc = 0x6e30 := by
    rw [probe.pc,init.spill.target_eq valid (i := 0) (by decide),target,if_pos zero]
  obtain ⟨idx,half⟩ := init.spill.selector valid (i := 0) (by decide)
  exact ⟨t,first.trans second,dest,probe.half.trans half,by rw [probe.index,idx],
    probe.regs.trans init.regs,init.spill.stable.trans (probe.heap valid (by decide)).stable,
    w,init,probe⟩

end Probe

theorem Front.firstProbe {x : Paid} {d w z m : MachineState} {y : ℕ}
    (f : Front x d w y z m a b) (held : Held a b s t)
    (l : FirstTip (height x.p) a s) (r : FirstTip (height x.p) b t) :
    ∃ u v, OwnerWalk x.h x.p s t u v 41 ∧ Probe.Cold (height x.p) s u ∧
      Probe.Cold (height x.p) t v ∧ v.getReg .x31 = u.getReg .x31 ∧
      v.getReg .x8 = u.getReg .x8 := by
  obtain ⟨left,right,argsEq,_⟩ := f.coldPair l r
  obtain ⟨u,run,one⟩ := Probe.cold left
  obtain ⟨v,run',two⟩ := Probe.cold right
  have valid : Valid (firstArgs (height x.p) s) := left.entry.valid
  obtain ⟨key,half⟩ := commonHalf (f.commonTable held) valid (i := 0) (by decide)
  exact ⟨u,v,Probe.measured x.h x.p one.stable two.stable run run' (by rw [one.pc]; decide)
    (two.pc.trans one.pc.symm),one,two,by rw [two.half,one.half,argsEq,half],
    by rw [two.index,one.index,argsEq,key]⟩

#print axioms StableWords.trans
#print axioms Probe.paired
#print axioms Probe.pairedAdvance
#print axioms Probe.cold
#print axioms Front.firstProbe
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
