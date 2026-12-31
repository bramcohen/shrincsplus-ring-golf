import SignHeadCalls
import SignHeadTransfer
import SignHeadOpened
import SignLoadedVisits

/-! On the paid branch, identify the fixed HT3 fields of the walk
returned by the charged lower searches. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
open HT3.Opening (Roots AtHT2 Cache High)
open PaidSign (Piece)
open Attached (Layer)
open Attached.Route (HeadTrail SaltRecords Retry height OwnerInputs)
open Attached.Route.HeadTrail (Blank LowerInputs Earlier Opening)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree old d s u : MachineState} {h : Hash} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {n b : Nat} {a : BitVec 256} {st : St} {seek : Layer → Nat}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

/-- The HT3 and lower projections are on the same live machine.
Keep the original tree for both the successful walk and its cache. -/
structure SavedScan (entry tree old : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n b : Nat) (st : St) : Prop where
  roots : Roots tree (S.chosen t.out)
  cache : Cache tree old (S.pair t.out)
  frame : High tree old
  live : Live entry h (TopTokens.mark (S.pair t.out))
    (inv entry h (TopTokens.mark (S.pair t.out))) n b st old
  choice : Chosen entry (TopTokens.mark (S.pair t.out)) tree

theorem SavedScan.data (r : SavedScan entry tree old S t h n b st) :
    Data entry tree old (TopTokens.mark (S.pair t.out)) :=
  ⟨r.choice,r.cache.data,r.live.tables.2.1.2,Stores.Menu.payload_iff.mp r.live.tables.2.2⟩

/-- These witnesses travel with the actual paid seek, including its
fixed HASH path. The ten bounds are conditional only on the three
lower-layer records in that walk. -/
structure SavedHead (entry old d u : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n b : Nat) (a : BitVec 256) (p : Place) (f : SaltRecords p a old d u) : Prop where
  hit : AttachedEntry entry h old d n b a p
  seen : HeadTrail f.prior
  opened : ∃ o, AtHT2 d f.prior.call2 S t p o
  blank : Blank d
  inputs : LowerInputs f.prior → HeadTrail.Inputs f.prior

theorem SavedHead.sources {f : SaltRecords p a old d u}
    (r : SavedHead entry old d u S t h n b a p f)
    (lower : LowerInputs f.prior) (keep : OwnerInputs u s)
    {j : Nat} {ps : Lower.Pairs} {k : Fin 4}
    (earlier : Earlier k u) (opening : Opening (OwnerCodec.tip j ps s)) :
    OwnerFinish.SourceBounds k (OwnerCodec.tip j ps s) :=
  keep.sources (f := f) r.seen (r.inputs lower) r.hit earlier opening

theorem SavedScan.to_owner_funded (scan : SavedScan (initialState legacy2752 .sign input) tree old
      S t h (n+1) (b+1) st) (z : Blank tree)
    (select : Digest.select (TopTokens.mark (S.pair t.out)) st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (search : Searches h (initialState legacy2752 .sign input) tree old
      (TopTokens.mark (S.pair t.out)) p n b seek) :
    let entry := initialState legacy2752 .sign input
    let mark := TopTokens.mark (S.pair t.out)
    let limit := lowerPrice seek + RingRows.price (height p).value.toNat 44
    Piece image h (Endpoint h s limit (fun v =>
      (∃ d w, Attached.Route.Search region old d p n b w v ∧ memory entry mark (Bitmap.mem v) ∧
        v.getWord32 0x100010 = 722181 ∧
        ∃ f : SaltRecords p a old d v, SavedHead entry old d v S t h n b a p f) ∨
      (∃ l, Retry entry h mark (memory entry mark) n b st p l v))) s limit := by
  intro entry mark limit
  have setup : Attached.Route.HeadSeek h region old p n b
      (fun v => v.getWord32 0x100010 = 722181) := by
    intro d w ring
    exact ring.seek_funded_inputs h storage
  have path := Runs.to_head_with (Searches.runs search) scan.live select pay scan.data setup
  dsimp only at path
  rw [lower_total] at path
  refine Piece.bind (c := 0) path ?_
  rintro v ⟨out,spent⟩
  refine ⟨0,.next ⟨?_,spent⟩⟩
  rcases out with ⟨d,w,hit,owner,mem,credit,f,trail⟩|retry
  · obtain ⟨o,at2⟩ := HeadTrail.selected f.prior scan.roots scan.cache hit
    have empty := z.decoded scan.frame hit
    exact .inl ⟨d,w,owner,mem,credit,f,hit,trail,⟨o,at2⟩,empty,fun lower => lower.opened empty at2⟩
  · exact .inr retry

theorem SavedScan.to_owner (scan : SavedScan (initialState legacy2752 .sign input) tree old
      S t h (n+1) (b+1) st) (z : Blank tree)
    (select : Digest.select (TopTokens.mark (S.pair t.out)) st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (search : Searches h (initialState legacy2752 .sign input) tree old
      (TopTokens.mark (S.pair t.out)) p n b seek) :
    let entry := initialState legacy2752 .sign input
    let mark := TopTokens.mark (S.pair t.out)
    let limit := lowerPrice seek + RingRows.price (height p).value.toNat 44
    Piece image h (Endpoint h s limit (fun v =>
      (∃ d w, Attached.Route.Search region old d p n b w v ∧ memory entry mark (Bitmap.mem v) ∧
        ∃ f : SaltRecords p a old d v, SavedHead entry old d v S t h n b a p f) ∨
      (∃ l, Retry entry h mark (memory entry mark) n b st p l v))) s limit := by
  intro entry mark limit
  refine Piece.bind (c := 0) (scan.to_owner_funded z select pay search) ?_
  rintro v ⟨out,spent⟩
  refine ⟨0,.next ⟨?_,spent⟩⟩
  rcases out with ⟨d,w,owner,mem,_,data⟩|retry
  · exact .inl ⟨d,w,owner,mem,data⟩
  · exact .inr retry

#print axioms SavedScan.data
#print axioms SavedHead.sources
#print axioms SavedScan.to_owner_funded
#print axioms SavedScan.to_owner
end Alias29.U2752.Signer.Scan.VisitData
