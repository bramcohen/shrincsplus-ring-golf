import SignLogCapLowerAgain2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Signer.Scan.Attached.Route.LowerCall (Again Stop Transfer)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootState drawChild)
open LogHeads.Scan (Suffix Held)
open TopSeek (first)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

structure Sweep (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (xs : List Word) (d : Word) : Prop where
  peer : ∃ ps ends, Resident l j n s ps ends
  draw : ∃ ps ends, Resident l k m s ps ends
  ctrl : s.getReg .x3 = 0xb2000
  base : first s (drawChild 0x92040 step) = lists l k
  lt : step/2 < m
  trail : ∀ x ∈ xs, Linked p l s (depth p l)
    (order (BitVec.ofNat 64 (step%2)) (record l k (step/2)) x)

structure Pending (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (xs : List Word) (d : Word) : Prop extends Sweep p l step j n k m s xs d where
  pc : s.pc = seekPC l
  root : s.getReg .x4 = 0x92040
  state : RootState s 0x92040 step
  held : Held s (live l j n) xs d

variable {l : Layer} {h : Hash} {p : Place} {s t u : MachineState}
    {step j n k m : ℕ} {d y : Word} {xs : List Word}

theorem Sweep.hit (a : Sweep p l step j n k m s (y::xs) d)
    (r : OnScan l step s) (ptr : s.getReg .x20 = record l k (step/2))
    (suf : Suffix s (live l j n) (y::xs) d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 19 ∧
      Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l t ∧
      ExceptRoot s t ∧ (∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) ∧
      ∀ h u, Again h l t u → Pending p l step j n k m u xs d := by
  obtain ⟨ps,ends,left⟩ := a.peer
  obtain ⟨qs,rest,right⟩ := a.draw
  obtain ⟨t,c,run,cost,out,st,b1,b2,held,_,regs⟩ := r.hit a.ctrl left right suf
  have path := a.trail y (List.mem_cons_self ..)
  rw [← r.side,← ptr] at path
  have source := room_live right.valid right.size ⟨step/2,a.lt,ptr⟩
  have partner := room_live left.valid left.size (suf.used y (List.mem_cons_self ..))
  have stop := out.stop (source.entry right.valid) (partner.entry left.valid) path
  have e : ExceptRoot s t := out.frame
  refine ⟨t,c,run,cost,out.transfer.1,out.transfer.2,stop,e,?_,?_⟩
  · intro z hz
    exact regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
  intro h u go
  obtain ⟨pc,root,state⟩ := resume_root st out.root go
  refine ⟨⟨⟨ps,ends,b1.resume go⟩,⟨qs,rest,b2.resume go⟩,go.next.ctrl,
    (supplier_again e go step).trans a.base,a.lt,?_⟩,pc,root,state,
    after_suffix go out.root left.valid left.size held⟩
  intro x hx
  exact (e.linked (a.trail x (List.mem_cons_of_mem _ hx))).resume go

#print axioms Sweep.hit
end Alias29.U2752.LogHeap.Meter
