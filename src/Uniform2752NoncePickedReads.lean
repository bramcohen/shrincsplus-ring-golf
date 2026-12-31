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
open _root_.Alias29.U2752.Signer.PackValue (addr)
open PathWire (profile topNode)
open Reveal.Opening (quarter)
open OwnerFinish (winningMark)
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

theorem Receipt.RemainingCells.matchedCells (c : l.RemainingCells r) (same : l.Shared r) :
    l.MatchedCells r :=
  ⟨c.saved,c.left,c.right,c.bank,c.ring,c.matched.tips same,c.top,c.topPath,
    c.matched.lowerPath same,c.ownerPath,c.matched,c.selected⟩

def ReachedRemaining (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      l.Calls → r.Calls → l.Shared r → l.x.rowIndex = r.x.rowIndex → l.RemainingCells r

theorem ReachedRemaining.matchesAt (a : s.ReachedRemaining D) : s.ReachedMatches D :=
  fun w v m n z y left right q e f l r al ar tl tr same row =>
    (a w v m n z y left right q e f l r al ar tl tr same row).matchedCells same

theorem reachedComparisonsOfRemaining (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (fixed : DirectGate.Fixed s.menu) (a : s.ReachedRemaining D) : s.ReachedComparisons D :=
  reachedComparisonsOfMatches hb fixed a.matchesAt

#print axioms Receipt.pickedAt
#print axioms Receipt.MatchedChoices.atDepth
#print axioms Receipt.MatchedChoices.siblingWords
#print axioms Receipt.MatchedChoices.tips
#print axioms Receipt.MatchedChoices.lowerPath
#print axioms Receipt.RemainingCells.matchedCells
#print axioms ReachedRemaining.matchesAt
#print axioms reachedComparisonsOfRemaining
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
