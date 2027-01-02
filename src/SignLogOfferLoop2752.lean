import SignLogOfferReserve2752


/-! See docs/reduction/SignLogOfferLoop2752.md. -/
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

open Attached.Route.LowerCall (Transfer)

structure Span (h : Hash) (l : Layer) (s t : MachineState) (b o fuel : Nat)
    (allowed : Query → Prop := fun _ => True) : Prop where
  fixed : FixedSegment image h (fun w => w = t) s b o
  permitted_path : ∃ n qs, Prefix image h (stop l) s t n ∧ TracePrefix h (stop l) s t n qs ∧
    n ≤ fuel ∧ ∀ q ∈ qs, allowed q

variable {b o f c d g : Nat} {I : MachineState → Nat → Nat → Prop}
variable {allowed : Query → Prop}

theorem Span.path (x : Span h l s t b o f allowed) :
    ∃ n qs, Prefix image h (stop l) s t n ∧ TracePrefix h (stop l) s t n qs ∧ n ≤ f := by
  obtain ⟨n,qs,pre,trace,hn,_⟩ := x.permitted_path
  exact ⟨n,qs,pre,trace,hn⟩

theorem Span.forget_permissions (x : Span h l s t b o f allowed) : Span h l s t b o f := by
  obtain ⟨n,qs,pre,trace,hn⟩ := x.path
  exact ⟨x.fixed,n,qs,pre,trace,hn,fun _ _ => trivial⟩

theorem Span.thenSpan (x : Span h l s t b o f allowed) (y : Span h l t u c d g allowed) :
    Span h l s u (b+c) (o+d) (f+g) allowed := by
  obtain ⟨n,qs,a,r,hn,aq⟩ := x.permitted_path
  obtain ⟨m,rs,j,k,hm,ar⟩ := y.permitted_path
  refine ⟨x.fixed.bind ?_,_,_,a.trans j,r.trans k,Nat.add_le_add hn hm,?_⟩
  · intro w e
    change w = t at e
    subst w
    exact y.fixed
  · intro q mem
    exact (List.mem_append.mp mem).elim (aq q) (ar q)

theorem Span.weaken (x : Span h l s t b o f allowed) (hb : b ≤ c) (ho : o ≤ d) (hf : f ≤ g) :
    Span h l s t c d g allowed := by
  obtain ⟨n,qs,a,r,hn,aq⟩ := x.permitted_path
  exact ⟨x.fixed.weaken hb ho,n,qs,a,r,hn.trans hf,aq⟩

def Search (h : Hash) (p : Place) (l : Layer) (I : MachineState → Nat → Nat → Prop)
    (allowed : Query → Prop := fun _ => True) : Prop :=
  ∀ s b o, I s b o → Environment l s →
    ∃ u c d left rest, Span h l s u c d (c+d) allowed ∧ c + left ≤ b ∧ d + rest ≤ o ∧
      Transfer s u ∧ pad u = pad s ∧ Stop p l u ∧ (∀ t, Again h l u t → I t left rest)

theorem loop_with_permissions {s : MachineState} {b o : Nat} (search : Search h p l I allowed)
    (offer_allowed : ∀ u, ∀ q ∈ offerCalls l u, allowed q) (start : I s b o) (env : Environment l s)
    (pos : 0 < slots s) (small : pad s < 14) :
    ∃ t, Span h l s t (b + slots s) (o + 206 * slots s + reserve s)
      (b + o + 12244 * slots s) allowed ∧ End p l s t := by
  generalize hslots : Attached.Route.LowerCall.slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing s b o with
  | h fuel ih =>
    obtain ⟨u,c,d,left,rest,first,hc,hd,tr,eq,stopAt,next⟩ := search s b o start env
    have rem := tr.slots_eq
    have state := tr.env env
    have sr : reserve u = reserve s := by unfold reserve; rw [eq]
    have su : pad u < 14 := eq.trans_lt small
    obtain ⟨v,k,path,trace,fixed,limit,out⟩ := priced h state stopAt
    have step : Span h l u v (offerCalls l u).length (206 + bonus l h u) 12244 allowed :=
      ⟨fixed,k,_,path,trace,limit,offer_allowed u⟩
    have used := first.thenSpan step
    have one : (offerCalls l u).length ≤ 1 := length_le
    rcases out with done | ⟨again,lt⟩
    · have final : bonus l h u ≤ reserve u := last_bonus su
      exact ⟨v,used.weaken (by omega) (by omega) (by omega),done.pre tr.frame⟩
    obtain ⟨sv,paid⟩ := again_bonus again su
    obtain ⟨t,tail,done⟩ :=
      ih (Attached.Route.LowerCall.slots v) (by omega) (s := v) (b := left) (o := rest)
        (next v again) (again.env state) (again_slots again) sv rfl
    exact ⟨t,(used.thenSpan tail).weaken (by omega) (by omega) (by omega),
      done.pre (tr.frame.trans (kept again.done))⟩

theorem loop {s : MachineState} {b o : Nat} (search : Search h p l I) (start : I s b o)
    (env : Environment l s) (pos : 0 < slots s) (small : pad s < 14) :
    ∃ t, Span h l s t (b + slots s) (o + 206 * slots s + reserve s)
      (b + o + 12244 * slots s) ∧ End p l s t :=
  loop_with_permissions search (fun _ _ _ => trivial) start env pos small

#print axioms Span.thenSpan
#print axioms loop_with_permissions

end Alias29.U2752.SignerLog.Scan.Offers
