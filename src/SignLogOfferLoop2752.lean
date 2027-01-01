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

structure Span (h : Hash) (l : Layer) (s t : MachineState) (b o fuel : Nat) : Prop where
  fixed : FixedSegment image h (fun w => w = t) s b o
  path : ∃ n qs, Prefix image h (stop l) s t n ∧ TracePrefix h (stop l) s t n qs ∧ n ≤ fuel

variable {b o f c d g : Nat} {I : MachineState → Nat → Nat → Prop}

theorem Span.thenSpan (x : Span h l s t b o f) (y : Span h l t u c d g) :
    Span h l s u (b+c) (o+d) (f+g) := by
  obtain ⟨n,qs,a,r,hn⟩ := x.path
  obtain ⟨m,rs,j,k,hm⟩ := y.path
  refine ⟨x.fixed.bind ?_,_,_,a.trans j,r.trans k,Nat.add_le_add hn hm⟩
  intro w e
  change w = t at e
  subst w
  exact y.fixed

theorem Span.weaken (x : Span h l s t b o f) (hb : b ≤ c) (ho : o ≤ d) (hf : f ≤ g) :
    Span h l s t c d g := by
  obtain ⟨n,qs,a,r,hn⟩ := x.path
  exact ⟨x.fixed.weaken hb ho,n,qs,a,r,hn.trans hf⟩

def Search (h : Hash) (p : Place) (l : Layer) (I : MachineState → Nat → Nat → Prop) : Prop :=
  ∀ s b o, I s b o → Environment l s →
    ∃ u c d left rest, Span h l s u c d (c+d) ∧ c + left ≤ b ∧ d + rest ≤ o ∧
      Transfer s u ∧ pad u = pad s ∧ Stop p l u ∧ (∀ t, Again h l u t → I t left rest)

theorem loop {s : MachineState} {b o : Nat} (search : Search h p l I) (start : I s b o) (env : Environment l s)
    (pos : 0 < slots s) (small : pad s < 14) :
    ∃ t, Span h l s t (b + slots s) (o + 206 * slots s + reserve s)
      (b + o + 12244 * slots s) ∧ End p l s t := by
  generalize hslots : Attached.Route.LowerCall.slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing s b o with
  | h fuel ih =>
    obtain ⟨u,c,d,left,rest,first,hc,hd,tr,eq,stopAt,next⟩ := search s b o start env
    have rem := tr.slots_eq
    have state := tr.env env
    have sr : reserve u = reserve s := by unfold reserve; rw [eq]
    have su : pad u < 14 := eq.trans_lt small
    obtain ⟨v,k,path,trace,fixed,limit,out⟩ := priced h state stopAt
    have step : Span h l u v (offerCalls l u).length (206 + bonus l h u) 12244 :=
      ⟨fixed,k,_,path,trace,limit⟩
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

end Alias29.U2752.SignerLog.Scan.Offers
