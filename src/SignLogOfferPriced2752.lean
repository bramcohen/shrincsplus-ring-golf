import SignLogOfferPrice2752


/-! See docs/reduction/SignLogOfferCost2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)

def bonus (l : Layer) (h : Hash) (s : MachineState) : Nat :=
  if drawn (parent l) s (h (query (parent l) s)) then 65536 else 0

theorem free {k : Nat} (path : Prefix image h (stop l) s t k)
    (tr : TracePrefix h (stop l) s t k []) (le : k ≤ 5) :
    FixedSegment image h (fun w => w = t) s 0 (198 + bonus l h s) := by
  obtain ⟨c,run⟩ := recover path tr
  have := max_cycles run
  exact (FixedSegment.steps run (FixedSegment.next (post := fun w => w = t) rfl)).weaken
    le_rfl (by omega)

theorem priced (h : Hash) (env : Environment l s) (start : Stop p l s) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k (offerCalls l s) ∧
      FixedSegment image h (fun w => w = t) s (offerCalls l s).length (198 + bonus l h s) ∧
      k ≤ 12244 ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s)) := by
  rcases start.pc with short|pc
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := miss h short start.ctrl env.link
    have different : s.pc ≠ (parent l).base := by rw [short]; cases l <;> decide
    rw [offerCalls,if_neg (fun v => different v.1)]
    exact ⟨t,3,r,c,free r c (by decide),by decide,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  by_cases empty : count s = 0
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := exhausted h pc start.ctrl env.link empty
    rw [offerCalls,if_neg (fun v => v.2 empty)]
    exact ⟨t,5,r,c,free r c le_rfl,by decide,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  obtain ⟨u,p0,q0,entry,out⟩ := priced_enter h pc start.ctrl env.state empty (start.pair pc empty)
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,result⟩ := conclusion pc empty start env d
  obtain ⟨b,ret,small⟩ := return_cost d.back.pc p2 q2 last
  have steps := body.bound
  rw [offerCalls,if_pos ⟨pc,empty⟩]
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),?_,by omega,result⟩
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) :=
    .steps (body.steps.trans ret) (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  refine whole.weaken le_rfl ?_
  unfold bonus
  split
  · omega
  next bad =>
    have := missCost bad
    omega

#print axioms free
#print axioms priced

end Alias29.U2752.SignerLog.Scan.Offers
