import SignLogCapWalkSubmit2752
import SignLogCapWalkDebit2752
import SignLogCapWalkMiss2752
import SignLogOwnerBody2752
import SignLogOwnerResolve2752

/-! A single positive-debit callback at the fixed hash. The 56 ordinary
cycles for any following orientation are separate. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer
open SignerLog (image)
open SignerLog.Scan
open OwnerPass
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
open Signer.Scan.Stores.OwnerOffer.Callback (Done Returned Away drawn)

variable {l : Tree} {s t u : MachineState} {a : BitVec 256}

def Outcome (l : Tree) (s t : MachineState) (a : BitVec 256) : Prop :=
  (Callback.Done l s t a ∧ Callback.status s a ≠ 4) ∨
  (Callback.status s a = 4 ∧ t.pc = l.link ∧ t.getReg .x10 = 0 ∧
    t.getReg .x2 = 0x18d0 ∧ ∀ x, Away x → x ≠ 0x2008 → t.getMem x = s.getMem x)

theorem epilogue (r : Returned l s u a) (link : s.getMem 0x100000 = l.link)
    (pair : Pair (regs s)) :
    ∃ t k, Steps image u k k t ∧ k ≤ 25 ∧ Outcome l s t a := by
  have choices : Callback.status s a = 0 ∨ Callback.status s a = 1 ∨
      Callback.status s a = 4 := by
    unfold Callback.status
    split_ifs <;> simp
  rcases or_assoc.mpr choices with ok|four
  · obtain ⟨v,k,moved,le,out⟩ := ordinary_return r link pair ok
    exact ⟨v,k,moved,le,.inl ⟨out,by rcases ok with x|x <;> rw [x] <;> decide⟩⟩
  · have ra := (r.frame 0x100000 (by unfold Away Signer.Scan.Stores.OwnerOffer.Outside; decide)).trans link
    obtain ⟨v,path,out⟩ := refused r.pc (r.result.trans four) ra
    refine ⟨v,17,path,by decide,.inr ⟨four,out.back,out.zero,out.stack.trans r.state,?_⟩⟩
    intro x hx _
    rw [MachineState.getMem,out.mem]
    exact r.frame x hx

theorem offer (h : Hash) (pc : s.pc = l.base) (ctrl : s.getReg .x3 = 0x100000)
    (sp : s.getReg .x2 = 0x18d0) (link : s.getMem 0x100000 = l.link)
    (more : count s ≠ 0) (pair : Pair (regs s)) (tab : Signer.OfferZero.Table s) :
    ∃ t, FixedSegment image h (fun v => t = v) s 1 (offerCost s (h (query s))) ∧
      Outcome l s t (h (query s)) := by
  obtain ⟨u,first,ans⟩ := submit_fixed h pc ctrl sp more pair
  obtain ⟨v,d,c,body,r,le,fast,_⟩ := Callback.Capped.after_hash ans sp tab
  obtain ⟨w,k,last,bound,out⟩ := epilogue r link pair
  have stop : FixedSegment image h (fun x => w = x) u 0 (c+k) :=
    .steps (o := 0) (body.trans last) (.next rfl)
  have route := first.bind (final := fun x => w = x) (b' := 0) (o' := c+k)
    (by rintro _ rfl; exact stop)
  refine ⟨w,route.weaken le_rfl ?_,out⟩
  unfold offerCost draws
  split
  · omega
  next no => have := fast no; omega

#print axioms epilogue
#print axioms offer
end Alias29.U2752.LogCap.OwnerWalk
