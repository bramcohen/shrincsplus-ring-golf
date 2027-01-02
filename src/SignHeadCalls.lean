import SignHeadRoute
import SignVisitLower

/-! The lower execution theorem already preserves the required
cells. Reuse that frame for the stronger head and salt interfaces. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open PaidSign (Piece)
open Attached (Layer)
open Attached.Route (Request Report HeadCalls HeadFrame HeadWord SaltCalls
  HeadTrail SaltRecords Retry height allowance)
open Attached.Route.LowerCall (safe_words)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree old d s t : MachineState} {h : Hash} {mark : Mark}
  {p : Place} {n b : Nat} {l : Layer} {a : BitVec 256} {st : St} {w : Work}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

/-- Keep both memory frames with the report of the very same run. -/
theorem Runs.framed (r : Runs h entry tree old mark p n b w)
    (start : Data entry tree old mark) (req : Request region old d p n b l s) :
    ∃ t k, RingRows.Run h s t k ∧ k ≤ w.budget l ∧ Report region p l s t ∧
      PathWire.Span s t ∧ HeadFrame s t := by
  have info := start.move req.extra
  obtain ⟨L,I,leaves,search⟩ := r req info
  obtain ⟨t,k,path,hk,report,frame⟩ :=
    Attached.Route.LowerCall.Tip.run req safe_words info.counts leaves search
  refine ⟨t,k,path,hk,report,?_,?_⟩
  · intro x lo hi
    exact frame x (.inr (.inr (.inl (by omega))))
  · intro x hx
    unfold HeadWord at hx
    exact frame x (.inr (.inr (.inl (by omega))))

theorem Runs.headCalls (r : Runs h entry tree old mark p n b w)
    (start : Data entry tree old mark) : HeadCalls h w.budget region old p n b := by
  intro d l s req
  obtain ⟨t,k,path,hk,report,frames⟩ := r.framed start req
  obtain ⟨o,run⟩ := path.piece (post := fun t => Report region p l s t ∧
    (t.getReg .x10 = 1 → PathWire.Span s t ∧ HeadFrame s t)) ⟨report,fun _ => frames⟩
  exact ⟨o,run.weaken hk le_rfl⟩

theorem Runs.saltCalls (r : Runs h entry tree old mark p n b w)
    (start : Data entry tree old mark) : SaltCalls h w.budget region old p n b := by
  apply SaltCalls.of_run
  intro d l s req
  obtain ⟨t,k,path,hk,report,span,frame⟩ := r.framed start req
  exact ⟨t,k,path,hk,report,fun _ => ⟨span,frame.salt⟩⟩

/-- Charge the leaf and search work, five initial tip blocks, the
three offer counters and the ring. Earlier retries retain their
actual debit through the same endpoint predicate. -/
theorem Runs.to_head_with {Q : MachineState → Prop}
    (r : Runs h (initialState legacy2752 .sign input) tree old mark p n b w)
    (live : Live (initialState legacy2752 .sign input) h mark
      (inv (initialState legacy2752 .sign input) h mark) (n+1) (b+1) st old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (start : Data (initialState legacy2752 .sign input) tree old mark)
    (setup : Attached.Route.HeadSeek h region old p n b Q) :
    let z := initialState legacy2752 .sign input
    let limit := w.total + 3316765 + RingRows.price (height p).value.toNat 44
    Piece image h (Endpoint h s limit (fun t =>
      (∃ d u, AttachedEntry z h old d n b a p ∧
        Attached.Route.Search region old d p n b u t ∧ memory z mark (Bitmap.mem t) ∧ Q t ∧
        ∃ f : SaltRecords p a old d t, HeadTrail f.prior) ∨
      (∃ l, Retry z h mark (memory z mark) n b st p l t))) s limit := by
  intro z limit
  have cost : limit = allowance w.budget (RingRows.price (height p).value.toNat 44) := by
    have bill := w.price
    unfold allowance at bill
    unfold limit allowance
    omega
  rw [cost]
  exact reached (Attached.Route.to_seek_head_with live (supported _ _) setup input start.high
    select pay start.heap.children (r.headCalls start))

theorem Runs.to_head (r : Runs h (initialState legacy2752 .sign input) tree old mark p n b w)
    (live : Live (initialState legacy2752 .sign input) h mark
      (inv (initialState legacy2752 .sign input) h mark) (n+1) (b+1) st old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (start : Data (initialState legacy2752 .sign input) tree old mark) :
    let z := initialState legacy2752 .sign input
    let limit := w.total + 3316765 + RingRows.price (height p).value.toNat 44
    Piece image h (Endpoint h s limit (fun t =>
      (∃ d u, AttachedEntry z h old d n b a p ∧
        Attached.Route.Search region old d p n b u t ∧ memory z mark (Bitmap.mem t) ∧
        ∃ f : SaltRecords p a old d t, HeadTrail f.prior) ∨
      (∃ l, Retry z h mark (memory z mark) n b st p l t))) s limit := by
  simpa only [true_and] using
    r.to_head_with live select pay start (Attached.Route.HeadSeek.plain h storage)

#print axioms Runs.framed
#print axioms Runs.headCalls
#print axioms Runs.saltCalls
#print axioms Runs.to_head_with
#print axioms Runs.to_head
end Alias29.U2752.Signer.Scan.VisitData
