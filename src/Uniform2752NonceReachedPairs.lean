import Uniform2752NonceSelectedQueries

/-! See ReaderReachedPairs2752. -/
namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Retry.A5 (callbackPair)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem Traverse.Won.callbackPairEq {k : Layer} {I J : Inputs} {G : Heap}
    {v x : MachineState} (a : Traverse.Won k I G v) (b : Traverse.Won k J G x) :
    callbackPair v = callbackPair x := by
  obtain ⟨t,lt,vt⟩ := a.view
  obtain ⟨u,ru,xu⟩ := b.view
  obtain ⟨e17,e18⟩ := Traverse.RootHit.same lt ru
  have cell {i : ℕ} {p : Word} (h : Slot k G i p) :
      v.getMem (p+8) ++ v.getMem p = x.getMem (p+8) ++ x.getMem p := by
    have l := view_words lt.real vt h
    have m := words_eq lt.real ru.real h
    have r := view_words ru.real xu h
    rw [l.1,l.2.1,m.1,m.2.1,r.1,r.2.1]
  unfold callbackPair
  rw [vt.1,vt.2.1,xu.1,xu.2.1,← e17,← e18]
  exact Prod.ext (cell lt.root_slots.1) (cell lt.root_slots.2)

#print axioms Traverse.Won.callbackPairEq
end Alias29.U2752.LogHeap.Logical

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.Compiler
open CappedWriter (Trial)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer selectedWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.Signer.PackValue (addr)
open PathWire (profile topNode)
open Reveal.Opening (quarter)
open OwnerFinish (winningMark)
open ShrincsGolfCandidate.S2795.Wire (query_word)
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

open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Stores.OwnerOffer (query words)
open Receipt (menuWords)

theorem ownerPairOfQuery {a b : MachineState} (e : query a = query b) :
    callbackPair a = callbackPair b := by
  have word (j : ℕ) (hj : j < 8*1) : words a j = words b j := by
    have h := congrArg (fun q : Query => unpackWord q.2 j) e
    simpa only [query,query_word 1 le_rfl _ hj] using h
  unfold callbackPair
  have a2 : a.getMem (a.getReg .x17) = b.getMem (b.getReg .x17) := word 2 (by decide)
  have a3 : a.getMem (a.getReg .x17+8) = b.getMem (b.getReg .x17+8) := word 3 (by decide)
  have a4 : a.getMem (a.getReg .x18) = b.getMem (b.getReg .x18) := word 4 (by decide)
  have a5 : a.getMem (a.getReg .x18+8) = b.getMem (b.getReg .x18+8) := word 5 (by decide)
  rw [a2,a3,a4,a5]

theorem Receipt.Shared.ownerQuery (same : l.Shared r) :
    query l.v = query r.v ↔ l.r.pair 0 = r.r.pair 0 := by
  constructor
  · exact fun e => ownerPairOfQuery e
  · intro e
    change callbackPair l.v = callbackPair r.v at e
    rw [(l.front.drawAddress l.held l.r).owner,(r.front.drawAddress r.held r.r).owner,
      same.accepted,e]

theorem Receipt.ownerModelPair (l : Receipt) {h : Stores.Owner.Height} {c : ℕ → ℕ}
    (roots : Roots h c l.v l.right) : l.r.pair 0 = callbackPair l.right :=
  ownerPairOfQuery (roots.agree l.front.pair.offer l.held).2.2.same.symm

structure Receipt.MatchedChoices (l r : Receipt) : Prop where
  owner : query l.v = query r.v
  upper : ∀ k : Layer, ∃ (I J : Inputs) (G : Heap),
    Won k I G (l.stop k) ∧ Won k J G (r.stop k)

theorem Receipt.MatchedChoices.pairs (c : l.MatchedChoices r) :
    ∀ i, l.r.pair i = r.r.pair i := by
  have upper (k : Layer) : callbackPair (l.stop k) = callbackPair (r.stop k) := by
    obtain ⟨_,_,_,a,b⟩ := c.upper k
    exact a.callbackPairEq b
  apply _root_.Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail.four
  · exact ownerPairOfQuery c.owner
  · exact upper .ht0
  · exact upper .ht1
  · exact upper .ht2

structure Receipt.MatchedCells (l r : Receipt) : Prop where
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
  matched : l.MatchedChoices r
  selected : ∀ k j, j < _root_.Alias29.U2752.Signer.Scan.Attached.count k →
    selectedWords k (l.stop k) (r.stop k) j

theorem Receipt.MatchedCells.selectedCells (a : l.MatchedCells r) : l.SelectedCells r :=
  ⟨a.saved,a.left,a.right,a.bank,a.ring,a.lower,a.top,a.topPath,a.lowPath,a.ownerPath,
    a.matched.pairs,a.selected⟩

def ReachedMatches (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      l.Calls → r.Calls → l.Shared r → l.x.rowIndex = r.x.rowIndex → l.MatchedCells r

theorem ReachedMatches.cells (a : s.ReachedMatches D) : s.ReachedCells D :=
  fun w v m n z y left right q e f l r al ar tl tr same row =>
    (a w v m n z y left right q e f l r al ar tl tr same row).selectedCells

theorem reachedComparisonsOfMatches (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (fixed : DirectGate.Fixed s.menu) (matched : s.ReachedMatches D) :
    s.ReachedComparisons D :=
  reachedComparisonsOfCells hb fixed matched.cells

#print axioms ownerPairOfQuery
#print axioms Receipt.Shared.ownerQuery
#print axioms Receipt.ownerModelPair
#print axioms Receipt.MatchedChoices.pairs
#print axioms Receipt.MatchedCells.selectedCells
#print axioms ReachedMatches.cells
#print axioms reachedComparisonsOfMatches
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
