import SignLogCapOfferPrefix2752
import SignLogOfferLoop2752
import SignLogCapMomentPaidOfferTrace2752

/-! Fixed-hash callback and loop allowing 56 cycles of orientation.
See docs/reduction/LogCapOfferReserve2752.md. -/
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (PrefixCalls steps_calls)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)

open Attached.Route.LowerCall (Transfer)

/-- The priced callback with its exact raw request list to the same endpoint. -/
theorem oriented_price_with_calls (h : Hash) (env : Environment l s) (start : Stop p l s)
    (small : pad s < 14) :
    ∃ (t : MachineState) (n : ℕ) (qs : List Query),
      FixedSegment image h (fun w => w = t) s 1 n ∧ PrefixCalls h image s t qs ∧
      (qs = [] ∨ qs = [query (parent l) s]) ∧
      ((End p l s t ∧ n ≤ 150 + reserve s) ∨
       (Again h l s t ∧ slots t + 1 = slots s ∧ n ≤ 150 + bonus l h s)) := by
  have spare : 65536 ≤ reserve s := by unfold reserve; omega
  rcases start.pc with short|pc
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := miss h short start.ctrl env.link
    obtain ⟨o,run⟩ := recover r c
    have := max_cycles run
    exact ⟨t,o+0,[],(FixedSegment.steps run (FixedSegment.next (post := fun w => w = t) rfl)).weaken (by decide) le_rfl,
      steps_calls h run,.inl rfl,
      .inl ⟨.miss env (back.trans (link l).symm) zero sp mem,by omega⟩⟩
  by_cases empty : count s = 0
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := exhausted h pc start.ctrl env.link empty
    obtain ⟨o,run⟩ := recover r c
    have := max_cycles run
    exact ⟨t,o+0,[],(FixedSegment.steps run (FixedSegment.next (post := fun w => w = t) rfl)).weaken (by decide) le_rfl,
      steps_calls h run,.inl rfl,
      .inl ⟨.miss env (back.trans (link l).symm) zero sp mem,by omega⟩⟩
  obtain ⟨u,out,entry,entryCalls⟩ := priced_enter_raw_calls h pc start.ctrl env.state empty (start.pair pc empty)
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨t,k,p2,q2,last,result⟩ := conclusion pc empty start env d
  obtain ⟨b,ret,low⟩ := return_cost d.back.pc p2 q2 last
  have tail := body.steps.trans ret
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) := .steps tail (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  have first : PrefixCalls h image s u [query (parent l) s] := ⟨40,entryCalls⟩
  refine ⟨t,_,[query (parent l) s],whole,first.trans (steps_calls h tail),.inr rfl,?_⟩
  rcases result with done|⟨again,left⟩
  · exact .inl ⟨done,by omega⟩
  refine .inr ⟨again,left,?_⟩
  unfold bonus
  split
  · omega
  next bad =>
    have cut : count v ≠ 0 := by rw [d.back.debit,← again.done.debit]; exact again.more
    have := continue_cost d.back.pc (d.back.result.trans (again_zero again)) cut ret last
    have := missCost bad
    omega

theorem oriented_price (h : Hash) (env : Environment l s) (start : Stop p l s)
    (small : pad s < 14) :
    ∃ t n, FixedSegment image h (fun w => w = t) s 1 n ∧
      ((End p l s t ∧ n ≤ 150 + reserve s) ∨
       (Again h l s t ∧ slots t + 1 = slots s ∧ n ≤ 150 + bonus l h s)) := by
  obtain ⟨t,n,_,fixed,_,_,result⟩ := oriented_price_with_calls h env start small
  exact ⟨t,n,fixed,result⟩

def OrientedSearch (h : Hash) (p : Place) (l : Layer)
    (I : MachineState → Nat → Nat → Prop) : Prop :=
  ∀ s b o, I s b o → Environment l s →
    ∃ u c d left rest, FixedSegment image h (fun w => w = u) s c d ∧
      c + left ≤ b ∧ d + rest ≤ o + 56 ∧ Transfer s u ∧ pad u = pad s ∧
      Stop p l u ∧ (∀ t, Again h l u t → I t left rest)

variable {b o f c d g : Nat} {I : MachineState → Nat → Nat → Prop}

private theorem join_fixed (x : FixedSegment image h (fun w => w = t) s b o)
    (y : FixedSegment image h (fun w => w = u) t c d) :
    FixedSegment image h (fun w => w = u) s (b+c) (o+d) := by
  refine x.bind ?_
  intro w e
  change w = t at e
  subst w
  exact y

theorem oriented_loop (search : OrientedSearch h p l I) (start : I s b o)
    (env : Environment l s) (pos : 0 < slots s) (small : pad s < 14) :
    ∃ t, FixedSegment image h (fun w => w = t) s
      (b + slots s) (o + 206 * slots s + reserve s) ∧ End p l s t := by
  generalize hslots : Attached.Route.LowerCall.slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing s b o with
  | h fuel ih =>
    obtain ⟨u,c,d,left,rest,first,hc,hd,tr,eq,stopAt,next⟩ := search s b o start env
    have rem := tr.slots_eq
    have state := tr.env env
    have sr : reserve u = reserve s := by unfold reserve; rw [eq]
    have su : pad u < 14 := eq.trans_lt small
    obtain ⟨v,n,cb,out⟩ := oriented_price h state stopAt su
    have used := join_fixed first cb
    rcases out with ⟨done,cap⟩ | ⟨again,lt,cap⟩
    · exact ⟨v,used.weaken (by omega) (by omega),done.pre tr.frame⟩
    obtain ⟨sv,paid⟩ := again_bonus again su
    obtain ⟨t,tail,done⟩ :=
      ih (Attached.Route.LowerCall.slots v) (by omega) (s := v) (b := left) (o := rest)
        (next v again) (again.env state) (again_slots again) sv rfl
    exact ⟨t,(join_fixed used tail).weaken (by omega) (by omega),
      done.pre (tr.frame.trans (kept again.done))⟩

#print axioms oriented_price_with_calls
#print axioms oriented_price
#print axioms oriented_loop
end Alias29.U2752.SignerLog.Scan.Offers
