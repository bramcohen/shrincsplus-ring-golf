import SignLogOfferDecision2752


/-! See docs/reduction/SignLogOfferBack2752.md. -/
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

private theorem debited (pc : s.pc = (parent l).base) (more : count s ≠ 0)
    (start : Stop p l s) (out : Completed (parent l) s t (h (query (parent l) s))) :
    End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s) := by
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact more (BitVec.eq_of_toNat_eq e)
  have closed {x : Word} (back : Back (parent l) t x) (tag : x = 0 ∨ x = 4) :
      End p l s t := by
    refine ⟨back.1.trans (link l),.inr (tag.imp (back.2.trans ·) (back.2.trans ·)),
      out.base,kept out,?_⟩
    intro yes
    have eq := back.2.symm.trans yes
    rcases tag with rfl|rfl <;> exact absurd eq (by decide)
  cases out.exit with
  | stop _ back => exact .inl (closed back (.inr rfl))
  | last _ _ back => exact .inl (closed back (.inl rfl))
  | veto _ _ back => exact .inl (closed back (.inl rfl))
  | resume _ more go =>
    refine .inr ⟨⟨out,go,out.debit.symm ▸ more,pc⟩,?_⟩
    unfold Attached.Route.LowerCall.slots at le ⊢
    rw [out.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ Stores.UpperOffer.count s from le),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  | select _ good back _ =>
    obtain ⟨pairs,path⟩ := start.path pc more good
    exact .inl ⟨back.1.trans (link l),.inl back.2,out.base,kept out,
      fun _ => ⟨pairs,path.picked out back⟩⟩

theorem conclusion (pc : s.pc = (parent l).base) (more : count s ≠ 0)
    (start : Stop p l s) (env : Environment l s)
    (d : Decision (parent l) s u (h (query (parent l) s))) :
    ∃ t k, Prefix image h (stop l) u t k ∧ TracePrefix h (stop l) u t k [] ∧
      k ≤ 25 ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s)) := by
  obtain ⟨t,k,x,y,cap,exit⟩ := decision_return h d env.link (start.pair pc more)
  refine ⟨t,k,x,y,cap,?_⟩
  rcases exit with ⟨_,back,flag,sp,mem⟩|out
  · refine .inl ⟨back,.inr (.inl flag),sp,?_,fun hit => absurd (flag.symm.trans hit) (by decide)⟩
    intro a ha
    refine (congrFun mem a).trans (d.back.frame a ⟨?_,?_,?_,?_⟩)
    · unfold Stores.UpperOffer.Outside
      unfold Safe at ha
      omega
    · unfold Safe at ha
      omega
    · unfold Safe at ha
      omega
    · rintro rfl
      exact absurd ha (by unfold Safe; decide)
  · exact debited pc more start out

def Body (l : Layer) (h : Hash) : Prop :=
  ∀ s u, Environment l s → Answered (parent l) s u (h (query (parent l) s)) →
    ∃ v k, Prefix image h (stop l) u v k ∧ TracePrefix h (stop l) u v k [] ∧
      k ≤ 12179 ∧ Decision (parent l) s v (h (query (parent l) s))

def offerCalls (l : Layer) (s : MachineState) : List Query :=
  if s.pc = (parent l).base ∧ count s ≠ 0 then [query (parent l) s] else []

theorem act (body : Body l h) (env : Environment l s) (start : Stop p l s) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k (offerCalls l s) ∧
      k ≤ 12244 ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s)) := by
  rcases start.pc with short|pc
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := miss h short start.ctrl env.link
    have different : s.pc ≠ (parent l).base := by rw [short]; cases l <;> decide
    rw [offerCalls,if_neg (fun v => different v.1)]
    exact ⟨t,3,r,c,by decide,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  by_cases empty : count s = 0
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := exhausted h pc start.ctrl env.link empty
    rw [offerCalls,if_neg (fun v => v.2 empty)]
    exact ⟨t,5,r,c,by decide,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  obtain ⟨u,p0,q0,out⟩ := enter h pc start.ctrl env.state empty (start.pair pc empty)
  obtain ⟨v,j,p1,q1,cap,d⟩ := body s u env out
  obtain ⟨t,k,p2,q2,last,result⟩ := conclusion pc empty start env d
  rw [offerCalls,if_pos ⟨pc,empty⟩]
  exact ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),by omega,result⟩

#print axioms debited
end Alias29.U2752.SignerLog.Scan.Offers
