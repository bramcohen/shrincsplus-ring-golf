import SignHeadAdmitted

/-! A fixed-hash prefix from a live scan to owner search or the
earlier retry branch. Preserve the per-visit and overall charges. -/
namespace Alias29.U2752.Signer.Scan.VisitData.SavedScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan)
open Alias29.U2752.Top (Top2752)
open PaidSign (Piece)
open Attached (Layer)
open Attached.Route (HeadTrail SaltRecords Retry height)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree old : MachineState} {h : Hash} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {n b r : Nat} {st : St} {seek : Layer → Nat}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

def price (p : Place) (seek : Layer → Nat) :=
  lowerPrice seek + RingRows.price (height p).value.toNat 44

def Remaining (entry tree : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n b : Nat) (fs : Loop.History Place) (p : Place) (seek : Layer → Nat) :=
  ∀ old tape s, SavedScan entry tree old S t h (n+1) (b+1) (fs,tape) →
    Paying old s (2^25 - (n+1)) (answer entry h n) p →
    Searches h entry tree old (TopTokens.mark (S.pair t.out)) p n b seek

/-- Keep the actual scan, digest and paying state with the records
or retry. Paths from the paying state have their own block meter. -/
def Receipt (entry tree : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n b : Nat) (fs : Loop.History Place) (p : Place) (seek : Layer → Nat)
    (v : MachineState) :=
  let mark := TopTokens.mark (S.pair t.out)
  let a := answer entry h n
  ∃ old tape s, SavedScan entry tree old S t h (n+1) (b+1) (fs,tape) ∧
    Paying old s (2^25 - (n+1)) a p ∧
    Endpoint h s (price p seek) (fun u =>
      (∃ d w, Attached.Route.Search region old d p n b w u ∧ memory entry mark (Bitmap.mem u) ∧
        ∃ f : SaltRecords p a old d u, SavedHead entry old d u S t h n b a p f) ∨
      (∃ l, Retry entry h mark (memory entry mark) n b (fs,tape) p l u)) v

/-- The owner seek includes the credit initialized by height dispatch.
A retry before that dispatch has exactly its original postcondition. -/
def FundedReceipt (entry tree : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n b : Nat) (fs : Loop.History Place) (p : Place) (seek : Layer → Nat)
    (v : MachineState) :=
  let mark := TopTokens.mark (S.pair t.out)
  let a := answer entry h n
  ∃ old tape s, SavedScan entry tree old S t h (n+1) (b+1) (fs,tape) ∧
    Paying old s (2^25 - (n+1)) a p ∧
    Endpoint h s (price p seek) (fun u =>
      (∃ d w, Attached.Route.Search region old d p n b w u ∧ memory entry mark (Bitmap.mem u) ∧
        u.getWord32 0x100010 = 722181 ∧
        ∃ f : SaltRecords p a old d u, SavedHead entry old d u S t h n b a p f) ∨
      (∃ l, Retry entry h mark (memory entry mark) n b (fs,tape) p l u)) v

theorem forget_credit {fs : Loop.History Place} {s : MachineState} {limit : Nat}
    (path : Piece image h (Endpoint h s limit
      (FundedReceipt entry tree S t h n b fs p seek)) s limit) :
    Piece image h (Endpoint h s limit (Receipt entry tree S t h n b fs p seek)) s limit := by
  refine Piece.bind (c := 0) path ?_
  rintro v ⟨⟨u,tape,paid,scan,pay,out,spent⟩,full⟩
  refine ⟨0,.next ⟨⟨u,tape,paid,scan,pay,?_,spent⟩,full⟩⟩
  rcases out with ⟨d,w,owner,mem,_,data⟩|retry
  · exact .inl ⟨d,w,owner,mem,data⟩
  · exact .inr retry

theorem through_funded (scan : SavedScan (initialState legacy2752 .sign input) tree old
      S t h (n+r+1) (b+1) st) (z : HeadTrail.Blank tree)
    (skip : ∀ i, n < i → i ≤ n+r →
      Digest.select (TopTokens.mark (S.pair t.out)) st.1
        (answer (initialState legacy2752 .sign input) h i) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) st.1
      (answer (initialState legacy2752 .sign input) h n) = some p)
    (rest : Remaining (initialState legacy2752 .sign input) tree S t h n b st.1 p seek) :
    let entry := initialState legacy2752 .sign input
    let limit := r+1 + price p seek
    Piece image h (Endpoint h old limit (FundedReceipt entry tree S t h n b st.1 p seek)) old limit := by
  intro entry limit
  apply reached
  refine Piece.bind (b := r+1) (c := price p seek)
    ⟨_,(scan.admitted skip hit).toFixed⟩ ?_
  rintro s ⟨u,tape,paid,pay⟩
  have owner := paid.to_owner_funded z hit pay (rest u tape s paid pay)
  refine Piece.bind (c := 0) owner ?_
  intro v done
  exact ⟨0,.next ⟨u,tape,s,paid,pay,done⟩⟩

theorem through (scan : SavedScan (initialState legacy2752 .sign input) tree old
      S t h (n+r+1) (b+1) st) (z : HeadTrail.Blank tree)
    (skip : ∀ i, n < i → i ≤ n+r →
      Digest.select (TopTokens.mark (S.pair t.out)) st.1
        (answer (initialState legacy2752 .sign input) h i) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) st.1
      (answer (initialState legacy2752 .sign input) h n) = some p)
    (rest : Remaining (initialState legacy2752 .sign input) tree S t h n b st.1 p seek) :
    let entry := initialState legacy2752 .sign input
    let limit := r+1 + price p seek
    Piece image h (Endpoint h old limit (Receipt entry tree S t h n b st.1 p seek)) old limit := by
  exact forget_credit (through_funded scan z skip hit rest)

#print axioms forget_credit
#print axioms through_funded
#print axioms through
end Alias29.U2752.Signer.Scan.VisitData.SavedScan
