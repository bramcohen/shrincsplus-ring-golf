import SignLogOfferLoop2752


/-! See docs/reduction/SignLogIndexedCover2752.md. -/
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

theorem priced_steps (h : Hash) (env : Environment l s) (start : Stop p l s) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k (offerCalls l s) ∧
      FixedSegment image h (fun w => w = t) s (offerCalls l s).length (198 + bonus l h s) ∧
      k ≤ 199 + bonus l h s ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s)) := by
  rcases start.pc with short|pc
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := miss h short start.ctrl env.link
    have different : s.pc ≠ (parent l).base := by rw [short]; cases l <;> decide
    rw [offerCalls,if_neg (fun v => different v.1)]
    exact ⟨t,3,r,c,free r c (by decide),by omega,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  by_cases empty : count s = 0
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := exhausted h pc start.ctrl env.link empty
    rw [offerCalls,if_neg (fun v => v.2 empty)]
    exact ⟨t,5,r,c,free r c le_rfl,by omega,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  obtain ⟨u,p0,q0,entry,out⟩ := priced_enter h pc start.ctrl env.state empty (start.pair pc empty)
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,result⟩ := conclusion pc empty start env d
  obtain ⟨b,ret,small⟩ := return_cost d.back.pc p2 q2 last
  have steps := body.bound
  rw [offerCalls,if_pos ⟨pc,empty⟩]
  have jb := body.steps.le_cycles
  have kb := ret.le_cycles
  have allowance : 39 + (c+b+0) ≤ 198 + bonus l h s := by
    unfold bonus
    split
    · omega
    next bad =>
      have := missCost bad
      omega
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),?_,by omega,result⟩
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) :=
    .steps (body.steps.trans ret) (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  exact whole.weaken le_rfl allowance

#print axioms priced_steps

variable {I : MachineState → Nat → Nat → Prop} {b o : Nat}

theorem loop_steps {s : MachineState} {b o : Nat} (search : Search h p l I) (start : I s b o) (env : Environment l s)
    (pos : 0 < slots s) (small : pad s < 14) :
    ∃ t, Span h l s t (b + slots s) (o + 198 * slots s + reserve s)
      (b + o + 199 * slots s + reserve s) ∧ End p l s t := by
  obtain ⟨u,c,d,left,rest,first,hc,hd,tr,eq,stopAt,next⟩ := search s b o start env
  have rem := tr.slots_eq
  have state := tr.env env
  have sr : reserve u = reserve s := by unfold reserve; rw [eq]
  have su : pad u < 14 := eq.trans_lt small
  obtain ⟨v,k,path,trace,fixed,limit,out⟩ := priced_steps h state stopAt
  have step : Span h l u v (offerCalls l u).length (198 + bonus l h u) (199 + bonus l h u) :=
    ⟨fixed,k,_,path,trace,limit,fun _ _ => trivial⟩
  have used := first.thenSpan step
  have one : (offerCalls l u).length ≤ 1 := length_le
  rcases out with done | ⟨again,lt⟩
  · have final : bonus l h u ≤ reserve u := last_bonus su
    exact ⟨v,used.weaken (by omega) (by omega) (by omega),done.pre tr.frame⟩
  obtain ⟨sv,paid⟩ := again_bonus again su
  obtain ⟨t,tail,done⟩ :=
    loop_steps search (next v again) (again.env state) (again_slots again) sv
  exact ⟨t,(used.thenSpan tail).weaken (by omega) (by omega) (by omega),
    done.pre (tr.frame.trans (kept again.done))⟩
termination_by slots s
decreasing_by omega

#print axioms loop_steps
end Alias29.U2752.SignerLog.Scan.Offers
