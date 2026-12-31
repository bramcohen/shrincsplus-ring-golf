import Uniform2752NonceTracedReceipt
import ReaderFieldsJoint2752
import SignOwnerPathInputs

/-! See ReaderReachedReads2752 and NonceHeadAssembly2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.Compiler
open CappedWriter (Trial)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.PackValue (triple addr)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Search input result)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer lower)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail (fieldOf labels nonces four)
open PathWire (profile observed topNode lowerNode ownerNode)
open Reveal.Opening (Row half quarter record)
open OwnerFinish (winningMark)
open Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l r : Receipt}

theorem Receipt.Shared.row (h : l.Shared r) : l.x.rowIndex = r.x.rowIndex := by
  rw [Paid.rowIndex,Paid.rowIndex,h.word,h.place]

namespace Receipt

def stop (l : Receipt) (k : Layer) := l.r.pr.first (lower k)

def Calls (l : Receipt) : Prop :=
  ∀ k : Layer, ∃ u v, Search l.x l.d l.mid k (input l.x k) u v (l.stop k) ∧
    (l.stop k).getReg .x10 = 1 ∧ (result l.x k).2.1 = true ∧
    SelectedUpper l.x.h k (l.stop k)

theorem callsOf (a : Traced l) : l.Calls := by
  intro k
  obtain ⟨u,v,search,one⟩ := a k
  obtain ⟨_,_,_,_,_,⟨_,upper,_⟩,_⟩ := search.selected one
  exact ⟨u,v,search,one,search.tag.mpr one,upper⟩

def tipAt (l : Receipt) :=
  OwnerCodec.tip l.x.rowIndex (observed (profile l.x.p) l.x.rowIndex l.v) l.v

def replyAt (l : Receipt) := l.x.h (Stores.OwnerOffer.query l.v)

def leftPtr (l : Receipt) := Row.half.sibling l.tipAt (l.tipAt.getReg .x17)
def rightPtr (l : Receipt) := Row.quarter.sibling l.tipAt (half l.tipAt)

def menuWords (u v : MachineState) (p q : Word) : Prop :=
  u.getMem (p+24) = v.getMem (q+24) ∧ u.getMem (p+32) = v.getMem (q+32) ∧
    u.getMem (p+40) = v.getMem (q+40)

theorem menuRecord {u v : MachineState} {p q : Word} (a : menuWords u v p q) :
    record u p = record v q := by
  unfold record
  rw [a.1,a.2.1,a.2.2]

def lowerNonce (l : Receipt) (k : Layer) :=
  Lower.nonce (l.stop k) (Lower.chosen (lower k) (_root_.Alias29.U2752.Signer.Scan.Attached.Route.row l.x.p k) 0
    (l.r.pr.pairs (lower k)))

def lowerLabel (l : Receipt) (k : Layer) :=
  Lower.label (lower k) (_root_.Alias29.U2752.Signer.Scan.Attached.Route.row l.x.p k) (l.r.pr.pairs (lower k)) (l.stop k)

def lowNode (l : Receipt) (k : Lower.Layer) (j : ℕ) :=
  lowerNode l.x.p k (l.r.pr.pairs k) (l.r.pr.first k) j

def ownNode (l : Receipt) (j : ℕ) :=
  ownerNode (profile l.x.p) l.x.rowIndex (observed (profile l.x.p) l.x.rowIndex l.v) l.i j

structure PhysicalReads (l r : Receipt) : Prop where
  saved : ∀ j, j = 1 ∨ 4 ≤ j ∧ j < 48 → _root_.Alias29.U2752.Signer.Scan.Attached.threeWords l.v r.v (addr j)
  upper : ∀ k, callbackPairAt k (l.stop k) (r.stop k)
  left : menuWords l.tipAt r.tipAt l.leftPtr r.leftPtr
  right : menuWords l.tipAt r.tipAt l.rightPtr r.rightPtr
  answer : l.replyAt = r.replyAt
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

theorem tipEq (l : Receipt) :
    OwnerCodec.tip l.x.rowIndex
      (observed (_root_.Alias29.U2752.Verifier.Descriptors.profileIndex l.r.a) l.x.rowIndex l.v)
      l.v = l.tipAt := by rw [l.r.idx]; rfl

theorem PhysicalReads.lowSaved (a : l.PhysicalReads r) (j : ℕ)
    (hj : j = 1 ∨ 4 ≤ j ∧ j < 48) : l.r.reads.saved j = r.r.reads.saved j := by
  obtain ⟨x,y,z⟩ := a.saved j hj
  change l.v.mem (addr j) = r.v.mem (addr j) at x
  change l.v.mem (addr j+8) = r.v.mem (addr j+8) at y
  change l.v.mem (addr j+16) = r.v.mem (addr j+16) at z
  change (triple l.v.mem j).toNat = (triple r.v.mem j).toNat
  unfold triple
  rw [x,y,z]

theorem PhysicalReads.highSaved (a : l.PhysicalReads r) (k : Layer)
    (i : ℕ) (hi : i < _root_.Alias29.U2752.Signer.Scan.Attached.count k) :
    l.r.reads.saved (fieldOf k+i) = r.r.reads.saved (fieldOf k+i) := by
  obtain ⟨_,_,_,c,hc,b,hb,cells⟩ := a.upper k
  have eq := _root_.Alias29.U2752.Signer.Scan.Attached.selected_record c hc b hb i hi (cells i hi)
  change (triple l.v.mem (fieldOf k+i)).toNat = (triple r.v.mem (fieldOf k+i)).toNat
  rw [l.head.fixedMark k i hi,r.head.fixedMark k i hi]
  exact congrArg (fun x => (OwnerCodec.bytes x).toNat) eq

theorem PhysicalReads.layers (a : l.PhysicalReads r) :
    ∀ j, l.r.reads.nonce j = r.r.reads.nonce j ∧ l.r.reads.leaf j = r.r.reads.leaf j := by
  have eq : ∀ j, nonces l.r.pr j = nonces r.r.pr j ∧ labels l.r.pr j = labels r.r.pr j := by
    apply four
    · exact a.lower .ht0
    · exact a.lower .ht1
    · exact a.lower .ht2
    · exact a.top
  intro j
  exact ⟨congrArg BitVec.toNat (eq j).1,congrArg (fun n => n / newCT j.val) (eq j).2⟩

theorem PhysicalReads.paths (a : l.PhysicalReads r) (same : l.Shared r) (i : Fin 36) :
    l.r.o.val i = r.r.o.val i := by
  have pk : profile l.x.p = profile r.x.p := congrArg profile same.place
  have usePair (u v : Word × Word)
      (hu : l.r.pr.earlier.Source l.x.rowIndex (observed (profile l.x.p) l.x.rowIndex l.v) i u)
      (hv : r.r.pr.earlier.Source r.x.rowIndex (observed (profile r.x.p) r.x.rowIndex r.v) i v)
      (eq : u = v) : l.r.o.val i = r.r.o.val i := by
    rw [l.r.source i u hu,r.r.source i v hv,eq]
  rcases PathWire.cover (profile l.x.p) i with ⟨j,hj,e⟩ | ⟨k,j,hj,e⟩ | ⟨j,hj,e⟩
  · have sameNode := a.topPath j hj
    refine usePair _ _ ?_ ?_ sameNode
    · exact .inl ⟨j,hj,e,rfl⟩
    · rw [pk] at hj
      exact .inl ⟨j,hj,e,rfl⟩
  · have sameNode := a.lowPath k j hj
    refine usePair _ _ ?_ ?_ sameNode
    · exact .inr (.inl ⟨k,j,hj,e,rfl⟩)
    · rw [pk] at hj e
      exact .inr (.inl ⟨k,j,hj,e,rfl⟩)
  · have sameNode := a.ownerPath j hj
    refine usePair _ _ ?_ ?_ sameNode
    · exact .inr (.inr ⟨j,hj,e,rfl⟩)
    · rw [pk] at hj e
      exact .inr (.inr ⟨j,hj,e,rfl⟩)

theorem Shared.compareReads (same : l.Shared r) (a : l.PhysicalReads r) :
    l.Comparisons r := by
  refine ⟨a.lowSaved 1 (.inl rfl),fun j lo hi => a.lowSaved j (.inr ⟨lo,hi⟩),
    ?_,?_,?_,?_,?_,?_,?_,a.layers,a.paths same⟩
  · intro j lo hi
    have e := a.highSaved .ht0 (j-69) (by simp only [_root_.Alias29.U2752.Signer.Scan.Attached.count]; omega)
    rwa [show fieldOf .ht0 + (j-69) = j by simp only [fieldOf]; omega] at e
  · intro j lo hi
    have e := a.highSaved .ht1 (j-91) (by simp only [_root_.Alias29.U2752.Signer.Scan.Attached.count]; omega)
    rwa [show fieldOf .ht1 + (j-91) = j by simp only [fieldOf]; omega] at e
  · intro j lo hi
    have e := a.highSaved .ht2 (j-112) (by simp only [_root_.Alias29.U2752.Signer.Scan.Attached.count]; omega)
    rwa [show fieldOf .ht2 + (j-112) = j by simp only [fieldOf]; omega] at e
  · simp only [Retained.reads,OwnerFinish.collect,l.tipEq,r.tipEq]
    exact congrArg (fun v => (OwnerCodec.bytes v).toNat) (menuRecord a.left)
  · simp only [Retained.reads,OwnerFinish.collect,l.tipEq,r.tipEq]
    exact congrArg (fun v => (OwnerCodec.bytes v).toNat) (menuRecord a.right)
  · intro j
    simp only [Retained.reads,OwnerFinish.collect,l.tipEq,r.tipEq]
    have bank : Reveal.lowerValue l.tipAt (winningMark l.replyAt j) =
        Reveal.lowerValue r.tipAt (winningMark r.replyAt j) := by
      have h := a.bank j
      rw [← a.answer]
      unfold Reveal.lowerValue
      rw [h.1,h.2.1,h.2.2]
    exact congrArg (fun v => (OwnerCodec.bytes v).toNat) bank
  · simp only [Retained.reads,OwnerFinish.collect,l.tipEq,r.tipEq]
    exact congrArg BitVec.toNat a.ring

#print axioms Shared.row
#print axioms callsOf
#print axioms menuRecord
#print axioms tipEq
#print axioms PhysicalReads.lowSaved
#print axioms PhysicalReads.highSaved
#print axioms PhysicalReads.layers
#print axioms PhysicalReads.paths
#print axioms Shared.compareReads
end Receipt

def ReachedReads (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      l.Calls → r.Calls → l.Shared r → l.x.rowIndex = r.x.rowIndex → l.PhysicalReads r

theorem reachedComparisonsOfReads (reads : s.ReachedReads D) : s.ReachedComparisons D := by
  intro w v m n z y a b q eq eq' l r atL atR tl tr same
  exact same.compareReads (reads w v m n z y a b q eq eq' l r atL atR
    (Receipt.callsOf tl) (Receipt.callsOf tr) same same.row)

theorem Reached.catalogOfReads {w : Trial Empty} {m : Message} {z : Signature CappedWriter.size} (a : s.Reached D w m z)
    (reads : s.ReachedReads D) : s.CatalogProof D w m z (s.reachedTable D) :=
  a.catalogOfComparisons (reachedComparisonsOfReads reads)

#print axioms reachedComparisonsOfReads
#print axioms Reached.catalogOfReads
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
