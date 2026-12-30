import SignLogCapWalkOffer2752
import SignLogCapWalkFrame2752

/-! Resolve the callback and the two direct miss sites. No block
allowance is consumed for a miss. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Pair count regs query Children)
open Signer.Scan.Stores.OwnerOffer.Callback (Resume Veto Back)
open Signer.Scan.Attached.Route (height)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Tree} {z tree s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place} {a : Budget} {live : Live}

theorem Miss.returned (out : Miss l s t) (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0) :
    Returned z tree h mark fs i j p t := by
  refine .inr ⟨retry.move ?_,out.back.trans link,out.stack.trans stack,.inl out.zero⟩
  intro x _
  rw [MachineState.getMem,out.mem]
  rfl

theorem terminal {done : MachineState → Prop} {n : Nat}
    {k : Nat} (run : ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps image s k n t)
    (pos : 0 < n) (le : n ≤ a.ordinary) (exit : done t) : Edge h done live a s := by
  apply Edge.step .plain n ⟨0,0,0,0⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,le⟩
  · simpa only [Budget.fuel,Budget.blocks,Ticket.fee,Nat.zero_add,Nat.mul_zero] using pos
  · exact .steps (o := 0) run (.next (.inl exit))

theorem miss_edge (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = l.link)
    (pc : s.pc = l.pc 55) (room : 3 ≤ a.ordinary) :
    Edge h (Returned z tree h mark fs i j p) live a s := by
  obtain ⟨t,run,out⟩ := miss pc ctrl ra
  exact terminal run (by decide) room (out.returned retry link stack)

theorem empty_edge (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = l.link)
    (pc : s.pc = l.base) (empty : count s = 0) (room : 5 ≤ a.ordinary) :
    Edge h (Returned z tree h mark fs i j p) live a s := by
  obtain ⟨t,run,out⟩ := empty_debit pc ctrl ra empty
  exact terminal run (by decide) room (out.returned retry link stack)

#print axioms Miss.returned
#print axioms terminal
#print axioms miss_edge
#print axioms empty_edge
end Alias29.U2752.LogCap.OwnerWalk
