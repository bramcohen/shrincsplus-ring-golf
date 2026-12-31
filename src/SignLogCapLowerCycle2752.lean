import SignLogCapLowerFresh2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again Stop Transfer)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootFresh)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

structure ToRoot (l : Layer) (step j n k m : ℕ) (t : MachineState) : Prop where
  pc : t.pc = seekPC l
  root : RootFresh t 0x92040 (step+1)
  peer : ∃ ps ends, Resident l j n t ps ends
  draw : ∃ qs rest, Resident l k m t qs rest

def Cycle (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (xs : List Word) (d : Word) (cap : ℕ) : Prop :=
  ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ cap ∧
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧ ExceptRoot s t ∧
    (∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) ∧
    ((xs = [] ∧ cost+1 ≤ cap ∧ ToRoot l step j n k m t) ∨
      (xs ≠ [] ∧ Stop p l t ∧ ∀ h u, Again h l t u →
        Pending p l step j n k m u xs.tail d))

variable {l : Layer} {p : Place} {s : MachineState} {step j n k m : ℕ}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {i : Fin 128}
    {xs : List Word} {d : Word}

theorem Pending.cycle (a : Pending p l step j n k m s xs d) (small : step+1 < 2^32) :
    Cycle p l step j n k m s xs d 38 := by
  cases xs with
  | nil =>
    obtain ⟨t,c,run,cost,pc,root,b1,b2,e,tr,pad,regs⟩ := a.advance small
    exact ⟨t,c,run,by omega,tr,pad,e,regs,.inl ⟨rfl,by omega,pc,root,b1,b2⟩⟩
  | cons x ys =>
    obtain ⟨t,c,run,cost,tr,pad,stop,e,regs,again⟩ := a.offer
    exact ⟨t,c,run,cost,tr,pad,e,regs,.inr ⟨by simp,stop,again⟩⟩

theorem ChildBack.cycle (a : ChildBack p l step j n k m s i)
    (left : Resident l j n s ps ends) (right : Resident l k m s qs rest)
    (small : step+1 < 2^32) :
    Cycle p l step j n k m s (ps i) (ends i) 34 := by
  obtain ⟨v,front,keep,scan,ptr,start,suf,_⟩ := a.start left right
  cases eq : ps i with
  | nil =>
    rw [eq] at suf
    obtain ⟨t,c,run,cost,pc,root,b1,b2,e,tr,pad,regs⟩ :=
      scan.advance small (left.mem keep.mem) (right.mem keep.mem) suf
    exact ⟨t,_,front.trans run,by omega,prepend keep tr,pad.trans (congrFun keep.mem _),
      fun x hx => (e x hx).trans (congrFun keep.mem _),
      fun z hz => (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h))),
      .inl ⟨rfl,by omega,pc,root,⟨ps,ends,b1⟩,⟨qs,rest,b2⟩⟩⟩
  | cons x ys =>
    rw [eq] at suf start
    obtain ⟨t,c,run,cost,tr,pad,stop,e,regs,again⟩ := start.hit scan ptr suf
    exact ⟨t,_,front.trans run,by omega,prepend keep tr,pad.trans (congrFun keep.mem _),
      fun x hx => (e x hx).trans (congrFun keep.mem _),
      fun z hz => (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h))),
      .inr ⟨by simp,stop,again⟩⟩

#print axioms ChildBack.cycle
#print axioms Pending.cycle
end Alias29.U2752.LogHeap.Meter
