import Uniform2752NoncePickedWords

/-! Apply picked_words only to the three retained stages of a reached pair.
See ReaderPickedWords2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Compiler
open CappedWriter (Trial)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer selectedWords lower)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.Signer.PackValue (addr triple)
open PathWire (profile topNode observed)
open Reveal.Opening (quarter)
open OwnerFinish (winningMark)
open Uniform2752.CountScreen (newCT)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail (fieldOf labels nonces four)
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

open _root_.Alias29.U2752.LogHeap.Logical (picked_words)
open Receipt (menuWords)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (Picked row depth row_eq)

theorem Receipt.pickedAt (l : Receipt) (k : Layer) :
    Picked l.x.p k (l.r.pr.pairs (lower k)) (l.stop k) := by
  cases k with
  | ht0 => exact l.head.stages.pickZero
  | ht1 => exact l.head.stages.pickOne
  | ht2 => exact l.head.stages.pickTwo

namespace Receipt.MatchedChoices

theorem atDepth (a : l.MatchedChoices r) (same : l.Shared r) (k : Layer)
    (j : ℕ) (hj : j ≤ depth l.x.p k) :
    l.r.pr.pairs (lower k) j = r.r.pr.pairs (lower k) j ∧
      ∀ c ∈ [(l.r.pr.pairs (lower k) j).1,(l.r.pr.pairs (lower k) j).2],
        ∀ d ∈ ([0,8,16] : List Word),
          (l.stop k).getMem (c+d) = (r.stop k).getMem (c+d) := by
  obtain ⟨_,_,_,u,v⟩ := a.upper k
  have b := r.pickedAt k
  rw [← same.place] at b
  exact picked_words u v (l.pickedAt k) b j hj

theorem siblingWords (a : l.MatchedChoices r) (same : l.Shared r) (k : Layer)
    (j : ℕ) (hj : j ≤ depth l.x.p k) :
    PathWire.words (l.stop k)
      (Lower.sibling (lower k) (row l.x.p k) j (l.r.pr.pairs (lower k))) =
    PathWire.words (r.stop k)
      (Lower.sibling (lower k) (row r.x.p k) j (r.r.pr.pairs (lower k))) := by
  obtain ⟨eq,both⟩ := a.atDepth same k j hj
  let c := Lower.sibling (lower k) (row l.x.p k) j (l.r.pr.pairs (lower k))
  have mem : c ∈ [(l.r.pr.pairs (lower k) j).1,(l.r.pr.pairs (lower k) j).2] := by
    unfold c Lower.sibling
    split <;> simp
  have ptr : Lower.sibling (lower k) (row r.x.p k) j (r.r.pr.pairs (lower k)) = c := by
    unfold c Lower.sibling
    rw [← same.place,eq]
  rw [ptr]
  have lo := both c mem 0 (by simp)
  rw [add_zero] at lo
  exact Prod.ext lo (both c mem 8 (by simp))

theorem tips (a : l.MatchedChoices r) (same : l.Shared r) (k : Layer) :
    l.lowerNonce k = r.lowerNonce k ∧ l.lowerLabel k = r.lowerLabel k := by
  obtain ⟨eq,both⟩ := a.atDepth same k 0 (Nat.zero_le _)
  let c := Lower.chosen (lower k) (row l.x.p k) 0 (l.r.pr.pairs (lower k))
  have mem : c ∈ [(l.r.pr.pairs (lower k) 0).1,(l.r.pr.pairs (lower k) 0).2] := by
    unfold c Lower.chosen
    split <;> simp
  have ptr : Lower.chosen (lower k) (row r.x.p k) 0 (r.r.pr.pairs (lower k)) = c := by
    unfold c Lower.chosen
    rw [← same.place,eq]
  constructor
  · unfold lowerNonce
    rw [ptr]
    exact congrArg (fun w : Word => (extractWord32 w 0).zeroExtend 64)
      (both c mem 16 (by simp))
  · exact congrArg (fun z : Word × Word => HT3.value z.1 z.2)
      (a.siblingWords same k 0 (Nat.zero_le _))

theorem lowerPath (a : l.MatchedChoices r) (same : l.Shared r) (k : Lower.Layer)
    (q : ℕ) (hq : q < PathWire.count (profile l.x.p) k) : l.lowNode k q = r.lowNode k q := by
  obtain ⟨i,rfl⟩ : ∃ i, lower i = k := by
    cases k with
    | ht0 => exact ⟨.ht0,rfl⟩
    | ht1 => exact ⟨.ht1,rfl⟩
    | ht2 => exact ⟨.ht2,rfl⟩
  have bound : PathWire.count (profile l.x.p) (lower i) - (q+1) + 1 ≤ depth l.x.p i := by
    rw [depth,row_eq,PathWire.lower_count]
    omega
  have e := a.siblingWords same i _ bound
  rw [row_eq,row_eq] at e
  unfold lowNode PathWire.lowerNode
  rw [show profile r.x.p = profile l.x.p from congrArg profile same.place.symm]
  exact e

end Receipt.MatchedChoices

structure Receipt.RemainingCells (l r : Receipt) : Prop where
  saved : ∀ j, j = 1 ∨ 4 ≤ j ∧ j < 48 → _root_.Alias29.U2752.Signer.Scan.Attached.threeWords l.v r.v (addr j)
  left : menuWords l.tipAt r.tipAt l.leftPtr r.leftPtr
  right : menuWords l.tipAt r.tipAt l.rightPtr r.rightPtr
  bank : ∀ j, _root_.Alias29.U2752.Signer.Scan.Attached.threeWords l.tipAt r.tipAt (winningMark l.replyAt j)
  ring : l.tipAt.getWord32 (quarter l.tipAt + 48) = r.tipAt.getWord32 (quarter r.tipAt + 48)
  top : HT3.nonceValue l.d l.x.p.2.2.2.val = HT3.nonceValue r.d r.x.p.2.2.2.val ∧
    HT3.label l.d l.x.p.2.2.2.val = HT3.label r.d r.x.p.2.2.2.val
  topPath : ∀ j, j < PathWire.topCount (profile l.x.p) →
    topNode l.x.p l.d j = topNode r.x.p r.d j
  ownerPath : ∀ j, j ≤ OwnerPath.top (PathWire.owner (profile l.x.p)) →
    l.ownNode j = r.ownNode j
  matched : l.MatchedChoices r
  selected : ∀ k j, j < _root_.Alias29.U2752.Signer.Scan.Attached.count k →
    selectedWords k (l.stop k) (r.stop k) j

namespace Receipt
theorem RemainingCells.lowSaved (a : l.RemainingCells r) (j : ℕ)
    (hj : j = 1 ∨ 4 ≤ j ∧ j < 48) : l.r.reads.saved j = r.r.reads.saved j := by
  obtain ⟨x,y,z⟩ := a.saved j hj
  change l.v.mem (addr j) = r.v.mem (addr j) at x
  change l.v.mem (addr j+8) = r.v.mem (addr j+8) at y
  change l.v.mem (addr j+16) = r.v.mem (addr j+16) at z
  change (triple l.v.mem j).toNat = (triple r.v.mem j).toNat
  unfold triple
  rw [x,y,z]

theorem highSavedAt (k : Layer) (pair : callbackPairAt k (l.stop k) (r.stop k))
    (i : ℕ) (hi : i < _root_.Alias29.U2752.Signer.Scan.Attached.count k) :
    l.r.reads.saved (fieldOf k+i) = r.r.reads.saved (fieldOf k+i) := by
  obtain ⟨_,_,_,c,hc,b,hb,cells⟩ := pair
  have eq := _root_.Alias29.U2752.Signer.Scan.Attached.selected_record c hc b hb i hi (cells i hi)
  change (triple l.v.mem (fieldOf k+i)).toNat = (triple r.v.mem (fieldOf k+i)).toNat
  rw [l.head.fixedMark k i hi,r.head.fixedMark k i hi]
  exact congrArg (fun x => (OwnerCodec.bytes x).toNat) eq

theorem RemainingCells.layers (a : l.RemainingCells r) (same : l.Shared r) :
    ∀ j, l.r.reads.nonce j = r.r.reads.nonce j ∧ l.r.reads.leaf j = r.r.reads.leaf j := by
  have eq : ∀ j, nonces l.r.pr j = nonces r.r.pr j ∧ labels l.r.pr j = labels r.r.pr j := by
    apply four
    · exact a.matched.tips same .ht0
    · exact a.matched.tips same .ht1
    · exact a.matched.tips same .ht2
    · exact a.top
  intro j
  exact ⟨congrArg BitVec.toNat (eq j).1,congrArg (fun n => n / newCT j.val) (eq j).2⟩

theorem RemainingCells.paths (a : l.RemainingCells r) (same : l.Shared r) (i : Fin 36) :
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
  · have sameNode := a.matched.lowerPath same k j hj
    refine usePair _ _ ?_ ?_ sameNode
    · exact .inr (.inl ⟨k,j,hj,e,rfl⟩)
    · rw [pk] at hj e
      exact .inr (.inl ⟨k,j,hj,e,rfl⟩)
  · have sameNode := a.ownerPath j hj
    refine usePair _ _ ?_ ?_ sameNode
    · exact .inr (.inr ⟨j,hj,e,rfl⟩)
    · rw [pk] at hj e
      exact .inr (.inr ⟨j,hj,e,rfl⟩)

theorem Shared.compareRemaining (same : l.Shared r) (a : l.RemainingCells r)
    (answer : l.replyAt = r.replyAt) (upper : ∀ k, callbackPairAt k (l.stop k) (r.stop k)) :
    l.Comparisons r := by
  refine ⟨a.lowSaved 1 (.inl rfl),fun j lo hi => a.lowSaved j (.inr ⟨lo,hi⟩),
    ?_,?_,?_,?_,?_,?_,?_,a.layers same,a.paths same⟩
  · intro j lo hi
    have e := highSavedAt .ht0 (upper .ht0) (j-69) (by simp only [_root_.Alias29.U2752.Signer.Scan.Attached.count]; omega)
    rwa [show fieldOf .ht0 + (j-69) = j by simp only [fieldOf]; omega] at e
  · intro j lo hi
    have e := highSavedAt .ht1 (upper .ht1) (j-91) (by simp only [_root_.Alias29.U2752.Signer.Scan.Attached.count]; omega)
    rwa [show fieldOf .ht1 + (j-91) = j by simp only [fieldOf]; omega] at e
  · intro j lo hi
    have e := highSavedAt .ht2 (upper .ht2) (j-112) (by simp only [_root_.Alias29.U2752.Signer.Scan.Attached.count]; omega)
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
      rw [← answer]
      unfold Reveal.lowerValue
      rw [h.1,h.2.1,h.2.2]
    exact congrArg (fun v => (OwnerCodec.bytes v).toNat) bank
  · simp only [Retained.reads,OwnerFinish.collect,l.tipEq,r.tipEq]
    exact congrArg BitVec.toNat a.ring

#print axioms RemainingCells.lowSaved
#print axioms highSavedAt
#print axioms RemainingCells.layers
#print axioms RemainingCells.paths
#print axioms Shared.compareRemaining
end Receipt

def ReachedRemaining (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      l.Calls → r.Calls → l.Shared r → l.x.rowIndex = r.x.rowIndex → l.RemainingCells r

theorem reachedComparisonsOfRemaining (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (fixed : DirectGate.Fixed s.menu) (a : s.ReachedRemaining D) : s.ReachedComparisons D := by
    intro w v m n z y left right q e f l r al ar tl tr same
    have c := a w v m n z y left right q e f l r al ar
      (Receipt.callsOf tl) (Receipt.callsOf tr) same same.row
    obtain ⟨answer,upper⟩ := same.callbacks (al.directReads left.fit hb fixed)
      (ar.directReads right.fit hb fixed) c.matched.pairs c.selected
    exact same.compareRemaining c answer upper

#print axioms Receipt.pickedAt
#print axioms Receipt.MatchedChoices.atDepth
#print axioms Receipt.MatchedChoices.siblingWords
#print axioms Receipt.MatchedChoices.tips
#print axioms Receipt.MatchedChoices.lowerPath
#print axioms reachedComparisonsOfRemaining
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
