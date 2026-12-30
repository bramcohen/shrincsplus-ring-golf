import SignLogLowerReturnSetup2752
import SignLogIndexedOffers2752

/-! Priced positive-count callbacks. Status four takes the installed
refusal epilogue, which returns zero to the lower caller. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent Safe Preserved Environment kept)
open Stores.UpperOffer (Pair regs count query Outside)
open Stores.UpperOffer.Callback (Away Unchanged Completed Decision status)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open TargetStages.Retry.A5 (BankFrame)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t u : MachineState} {h : Hash} {a : BitVec 256}

def CallbackResult (l : Layer) (s t : MachineState) (a : BitVec 256) : Prop :=
  (status (parent l) s a = 4 ∧ t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧
    t.getReg .x2 = 0x18d0) ∨
  (status (parent l) s a ≠ 4 ∧ Completed (parent l) s t a)

theorem bankAway (q : Word) (lo : 0x800000 ≤ q.toNat) : Away q := by
  refine ⟨by unfold Outside; omega,by omega,by omega,?_⟩
  rintro rfl
  exact absurd lo (by decide)

theorem callbackReturn (h : Hash) (d : Decision (parent l) s u a)
    (ra : s.getMem 0xb2000 = resultPC l) (pair : Pair (regs s)) :
    ∃ t k, Prefix image h (stop l) u t k ∧ TracePrefix h (stop l) u t k [] ∧
      k ≤ 25 ∧ Preserved s t ∧ BankFrame s t ∧ CallbackResult l s t a := by
  by_cases four : status (parent l) s a = 4
  · have link := (d.back.frame 0xb2000 (by unfold Away Outside Unchanged; decide)).trans ra
    obtain ⟨v,path,tr,pc,zero,sp,mem⟩ := refused h d.back.pc (d.back.result.trans four) link
    refine ⟨v,17,path,tr,by decide,?_,?_,.inl ⟨four,pc,zero,sp.trans d.back.state⟩⟩
    · intro q safe
      refine (congrFun mem q).trans (d.back.frame q ⟨?_,?_,?_,?_⟩)
      · unfold Outside
        unfold Safe at safe
        omega
      · unfold Safe at safe
        omega
      · unfold Safe at safe
        omega
      · rintro rfl
        exact absurd safe (by unfold Safe; decide)
    · intro q lo _
      exact (congrFun mem q).trans (d.back.frame q (bankAway q lo))
  obtain ⟨v,k,path,tr,bound,exit⟩ := decision_return h d ra pair
  rcases exit with bad|out
  · exact (four bad.1).elim
  refine ⟨v,k,path,tr,bound,kept out,?_,.inr ⟨four,out⟩⟩
  intro q lo _
  exact out.frame q (bankAway q lo) (by rintro rfl; exact absurd lo (by decide))

theorem pricedCallback (h : Hash) (env : Environment l s) (pc : s.pc = (parent l).base)
    (ctrl : s.getReg .x3 = 0xb2000) (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [query (parent l) s] ∧
      FixedSegment image h (fun w => w = t) s 1 (173 + bonus l h s) ∧
      k ≤ 174 + bonus l h s ∧ Preserved s t ∧ BankFrame s t ∧
      CallbackResult l s t (h (query (parent l) s)) := by
  obtain ⟨u,p0,q0,entry,out⟩ := priced_enter h pc ctrl env.state more pair
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,frame,banks,result⟩ := callbackReturn h d env.link pair
  obtain ⟨b,ret,small⟩ := return_cost d.back.pc p2 q2 last
  have steps := body.bound
  have jb := body.steps.le_cycles
  have kb := ret.le_cycles
  -- Off the draw branch the entry, body and return cost at most 39 + 73 + 61.
  have allowance : 39 + (c+b+0) ≤ 173 + bonus l h s := by
    unfold bonus
    split
    · omega
    next bad =>
      have := missCost bad
      omega
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),?_,by omega,frame,banks,result⟩
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) :=
    .steps (body.steps.trans ret) (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  exact whole.weaken le_rfl allowance

#print axioms bankAway
#print axioms callbackReturn
#print axioms pricedCallback
end Alias29.U2752.SignerLog.Scan.Offers
