import Uniform2752NonceReachedReads
import Uniform2752NonceDirectGate
import SignLogRetainedPair2752

/-! Selected packet comparisons for two reached receipts. See ReaderSelectedQueries2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.Compiler
open CappedWriter (Trial size)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer selectedWords)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent Preserved kept)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open _root_.Alias29.U2752.Signer.PackValue (addr)
open PathWire (profile topNode)
open Reveal.Opening (quarter)
open OwnerFinish (winningMark)
open Stores.UpperOffer.Callback (Completed Back)
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Verifier.DrawEntry (request)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l r : Receipt}
  {w v : Trial Empty} {m n : Message} {z y : Signature size}

theorem directAtAddress {u : MachineState} {A : Uniform2752.Digest.Accepted} {i : Fin 4}
    (a : CallbackAddress u A i) : DirectGate.Direct (request A i (callbackPair u)) := by
  rw [← a.packet]
  refine DirectGate.offer rfl ?_
  have small := drawLeafSmall A i
  rw [w0,query_word 1 le_rfl _ (by decide),callbackTag a,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 4 + i.val * 2^8 + Verifier.DrawEntry.leaf A i * 2^12 < 2^64 by omega)]
  omega

def Receipt.DirectReads (l : Receipt) (h : Hash) : Prop :=
  ∀ q, DirectGate.Direct q → l.x.h q = h q

theorem Receipt.At.directReads {q} (a : l.At s w m q z) (fit : s.Fits D w)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu) : l.DirectReads s.hash := by
  obtain ⟨_,_,_,_,_,_,g,f,att,_,keep⟩ := fit
  intro t direct
  rw [a.hash]
  exact DirectGate.read att keep hb (show DirectGate.Fixed (f.menu s.menu s.hash) from fixed) direct

theorem Receipt.ownerReply (l : Receipt) (h : Hash) (read : l.DirectReads h) :
    l.replyAt = h (request l.r.a 0 (l.r.pair 0)) := by
  have a := l.front.drawAddress l.held l.r
  unfold replyAt
  rw [a.owner]
  exact read _ (directAtAddress a)

def Receipt.UpperAt (l : Receipt) (h : Hash) (k : Layer) : Prop :=
  ∃ u, Completed (parent k) u (l.stop k)
      (h (request l.r.a (upperIndex (parent k)) (l.r.pair (upperIndex (parent k))))) ∧
    Back (parent k) (l.stop k) 1

theorem Receipt.upperAt (l : Receipt) (h : Hash) (read : l.DirectReads h)
    (k : Layer) : l.UpperAt h k := by
  have stage : ∃ u, StageReturn l.x l.d k u (l.stop k) := by
    cases k with
    | ht0 => exact ⟨_,l.head.stages.zero⟩
    | ht1 => exact ⟨_,l.head.stages.one⟩
    | ht2 => exact ⟨_,l.head.stages.two⟩
  obtain ⟨u,st⟩ := stage
  obtain ⟨p,pair,dn,hit⟩ := st.call
  have frame : Preserved u p := fun q hq => ((kept dn) q hq).symm.trans (st.keep q hq)
  have a := st.address l.r frame
  have eq : l.r.pair (upperIndex (parent k)) = callbackPair p := by
    rw [← callbackPairKept dn pair]
    cases k <;> rfl
  refine ⟨p,?_,hit⟩
  rw [eq]
  rw [a.upper (h := parent k),read _ (directAtAddress a)] at dn
  exact dn

theorem Receipt.Shared.callbacks {h : Hash} (same : l.Shared r)
    (left : l.DirectReads h) (right : r.DirectReads h)
    (pairs : ∀ i, l.r.pair i = r.r.pair i)
    (cells : ∀ k j, j < _root_.Alias29.U2752.Signer.Scan.Attached.count k →
      selectedWords k (l.stop k) (r.stop k) j) :
    l.replyAt = r.replyAt ∧ ∀ k, callbackPairAt k (l.stop k) (r.stop k) := by
  constructor
  · rw [l.ownerReply h left,r.ownerReply h right,same.accepted,pairs]
  · intro k
    obtain ⟨u,c,hit⟩ := l.upperAt h left k
    obtain ⟨t,d,other⟩ := r.upperAt h right k
    rw [same.accepted,pairs] at c
    exact ⟨u,t,_,c,hit,d,other,cells k⟩

open Receipt (menuWords)
structure Receipt.SelectedCells (l r : Receipt) : Prop where
  saved : ∀ j, j = 1 ∨ 4 ≤ j ∧ j < 48 → _root_.Alias29.U2752.Signer.Scan.Attached.threeWords l.v r.v (addr j)
  left : menuWords l.tipAt r.tipAt l.leftPtr r.leftPtr
  right : menuWords l.tipAt r.tipAt l.rightPtr r.rightPtr
  bank : ∀ j, _root_.Alias29.U2752.Signer.Scan.Attached.threeWords l.tipAt r.tipAt (winningMark l.replyAt j)
  ring : l.tipAt.getWord32 (quarter l.tipAt + 48) = r.tipAt.getWord32 (quarter r.tipAt + 48)
  lower : ∀ k, l.lowerNonce k = r.lowerNonce k ∧ l.lowerLabel k = r.lowerLabel k
  top : HT3.nonceValue l.d l.x.p.2.2.2.val = HT3.nonceValue r.d r.x.p.2.2.2.val ∧
    HT3.label l.d l.x.p.2.2.2.val = HT3.label r.d r.x.p.2.2.2.val
  topPath : ∀ j, j < PathWire.topCount (profile l.x.p) →
    topNode l.x.p l.d j = topNode r.x.p r.d j
  lowPath : ∀ k j, j < PathWire.count (profile l.x.p) k → l.lowNode k j = r.lowNode k j
  ownerPath : ∀ j, j ≤ OwnerPath.top (PathWire.owner (profile l.x.p)) →
    l.ownNode j = r.ownNode j
  pairs : ∀ i, l.r.pair i = r.r.pair i
  selected : ∀ k j, j < _root_.Alias29.U2752.Signer.Scan.Attached.count k →
    selectedWords k (l.stop k) (r.stop k) j

theorem Receipt.SelectedCells.reads {h : Hash} (c : l.SelectedCells r)
    (same : l.Shared r) (left : l.DirectReads h) (right : r.DirectReads h) :
    l.PhysicalReads r := by
  obtain ⟨answer,upper⟩ := same.callbacks left right c.pairs c.selected
  exact ⟨c.saved,upper,c.left,c.right,answer,c.bank,c.ring,c.lower,c.top,
    c.topPath,c.lowPath,c.ownerPath⟩

def ReachedCells (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      l.Calls → r.Calls → l.Shared r → l.x.rowIndex = r.x.rowIndex → l.SelectedCells r

theorem reachedComparisonsOfCells (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (cells : s.ReachedCells D) : s.ReachedComparisons D := by
  apply reachedComparisonsOfReads
  intro w v m n z y a b q eq eq' l r atL atR tl tr same row
  exact (cells w v m n z y a b q eq eq' l r atL atR tl tr same row).reads same
    (atL.directReads a.fit hb fixed) (atR.directReads b.fit hb fixed)

theorem Reached.catalogOfCells (a : s.Reached D w m z)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu) (cells : s.ReachedCells D) :
    s.CatalogProof D w m z (s.reachedTable D) :=
  a.catalogOfComparisons (reachedComparisonsOfCells hb fixed cells)

#print axioms directAtAddress
#print axioms Receipt.At.directReads
#print axioms Receipt.ownerReply
#print axioms Receipt.upperAt
#print axioms Receipt.Shared.callbacks
#print axioms Receipt.SelectedCells.reads
#print axioms reachedComparisonsOfCells
#print axioms Reached.catalogOfCells
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
