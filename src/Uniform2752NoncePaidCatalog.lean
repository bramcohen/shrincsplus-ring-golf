import Uniform2752NonceLowSaved
import ReaderInstalledZeros2752
import Uniform2752NoncePhysicalPair
import Uniform2752NonceTopFields
import Uniform2752NonceTopPass

/-! Compare the paid receipts used to back this particular catalog.
See ReaderBackedPredicate2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l r : Receipt}
  {w v : Trial Empty} {m n : Message} {z y : Signature size} {q : TicketRow.Key}

open _root_.Alias29.U2752.Signer.PackValue (addr)
open PathWire (profile)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (topFields inputLeaves)
open Reveal.Opening (quarter)
open Receipt (menuWords)
open Uniform2752.Reader.PlaceLayers (cls)
open TopReplay (CoeffAt Scheduled mixed)

def paidReceipt : ReceiptRule := fun _ _ _ l => PaidKept l.x ∧ OrdinaryRows l.x l.a

theorem Receipt.At.allLabels (al : l.At s w m q z) (fit : s.Fits D w) (hb : Bank.book ⊆ D) :
    U (sampled l.x.sk l.x.h) l.x.h = U s.seed s.hash := by
  obtain ⟨_,_,_,_,_,_,_,_,att,_,keep⟩ := fit
  have cover (c : DCell) : deepQuery c ∈ D := hb (Bank.included rfl)
  rw [al.sk,al.hash]
  refine (seed_congr _ s.seed w.h ?_).trans (labels_eq s.seed s.hash w.h ?_).symm
  · exact fun l seed => readSeed att keep cover l seed
  · exact fun l ok ns => (readDeep att keep cover l ok ns).symm

theorem Receipt.At.lowWordsAcross_of_slots {t : Source V}
    (al : l.At s w m q z) (ar : r.At t v n q y)
    (left : s.Fits D w) (right : t.Fits D v) (hb : Bank.book ⊆ D)
    (rl : OrdinaryRows l.x l.a) (rr : OrdinaryRows r.x r.a) (same : l.Shared r)
    (i : ℕ) (range : i = 1 ∨ 4 ≤ i ∧ i < 48)
    (slot : Count.lowSlot r.r.a (widen (packed r.x.p)) (U s.seed s.hash) i =
      Count.lowSlot r.r.a (widen (packed r.x.p)) (U t.seed t.hash) i) : threeWords l.v r.v (addr i) := by
  have a := Count.lowSaved l.r rl l.held.left i range
  have b := Count.lowSaved r.r rr r.held.left i range
  rw [al.allLabels left hb,same.place,same.accepted] at a
  rw [ar.allLabels right hb] at b
  have eq := a.trans (slot.trans b.symm)
  exact ⟨congrArg Verifier.Unary.Node.lo eq,congrArg Verifier.Unary.Node.mid eq,
    congrArg Verifier.Unary.Node.high eq⟩

theorem Receipt.At.lowWordsAcross {t : Source V}
    (al : l.At s w m q z) (ar : r.At t v n q y)
    (left : s.Fits D w) (right : t.Fits D v) (hb : Bank.book ⊆ D)
    (labels : U s.seed s.hash = U t.seed t.hash)
    (rl : OrdinaryRows l.x l.a) (rr : OrdinaryRows r.x r.a) (same : l.Shared r)
    (i : ℕ) (range : i = 1 ∨ 4 ≤ i ∧ i < 48) : threeWords l.v r.v (addr i) :=
  al.lowWordsAcross_of_slots ar left right hb rl rr same i range (by rw [labels])

theorem Receipt.At.lowWords (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Fits D w) (right : s.Fits D v) (hb : Bank.book ⊆ D)
    (rl : OrdinaryRows l.x l.a) (rr : OrdinaryRows r.x r.a) (same : l.Shared r)
    (i : ℕ) (range : i = 1 ∨ 4 ≤ i ∧ i < 48) : threeWords l.v r.v (addr i) :=
  al.lowWordsAcross ar left right hb rfl rl rr same i range

structure Receipt.PaidCells (l r : Receipt) : Prop where
  left : menuWords l.tipAt r.tipAt l.leftPtr r.leftPtr
  right : menuWords l.tipAt r.tipAt l.rightPtr r.rightPtr
  ring : l.tipAt.getWord32 (quarter l.tipAt + 48) = r.tipAt.getWord32 (quarter r.tipAt + 48)
  ownerPath : ∀ j, j ≤ OwnerPath.top (PathWire.owner (profile l.x.p)) →
    l.ownNode j = r.ownNode j
  owner : Stores.OwnerOffer.query l.v = Stores.OwnerOffer.query r.v

def ReachedPaidCells (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      l.Calls → r.Calls → PaidKept l.x → PaidKept r.x → l.Shared r →
        l.x.rowIndex = r.x.rowIndex → l.PaidCells r

/- ReaderOwnerCarry2752. The owner carry precedes comparison of the offer. -/
theorem Receipt.At.active (al : l.At s w m q z) (left : s.Reached D w m z) :
    s.menu.active l.x.p := by
  rw [al.place,← left.fit.2.1]
  exact left.kept

theorem Receipt.Shared.upperFields (same : l.Shared r)
    (tl : l.Calls) (tr : r.Calls) {raw : RawTable} {H : Hash}
    (topLeaves : evalWithAnswerFn l.x.h (Top.leaves l.x.sk) =
      evalWithAnswerFn r.x.h (Top.leaves r.x.sk))
    (dl : l.DirectReads H) (dr : r.DirectReads H)
    (cx : CoeffAt l.x.sk raw l.x.h) (cy : CoeffAt r.x.sk raw r.x.h)
    (sx : Scheduled raw H l.x.h) (sy : Scheduled raw H r.x.h) :
    (HT3.nonceValue l.d l.x.p.2.2.2.val = HT3.nonceValue r.d r.x.p.2.2.2.val ∧
      HT3.label l.d l.x.p.2.2.2.val = HT3.label r.d r.x.p.2.2.2.val) ∧
    (∀ j, j < PathWire.topCount (profile l.x.p) →
      PathWire.topNode l.x.p l.d j = PathWire.topNode r.x.p r.d j) ∧
    (result l.x .ht0).2.2 = (result r.x .ht0).2.2 ∧
    ∀ k : Attached.Layer, ∃ (I J : Inputs) (G : Heap),
      Won k I G (l.stop k) ∧ Won k J G (r.stop k) := by
  have pass : evalWithAnswerFn l.x.h (Top.fullPass (inputLeaves l.x.h l.x.sk)) =
      evalWithAnswerFn r.x.h (Top.fullPass (inputLeaves r.x.h r.x.sk)) := by
    unfold inputLeaves
    rw [topLeaves]
    exact TopReplay.passRead _ _ _ (fun t h => (dl t h).trans (dr t h).symm)
  obtain ⟨top,topPath⟩ := topFields l.launch r.launch same.place pass
  have target : l.mid.getMem 0x18f0 = r.mid.getMem 0x18f0 := by
    rw [l.launch.top.target,r.launch.top.target,top.2]
  have step (k : Attached.Layer) (inc : input l.x k = input r.x k) :
      (∃ (I J : Inputs) (G : Heap), Won k I G (l.stop k) ∧ Won k J G (r.stop k)) ∧
        (result l.x k).2 = (result r.x k).2 := by
    obtain ⟨_,_,search,one,_⟩ := tl k
    obtain ⟨_,_,other,two,_⟩ := tr k
    obtain ⟨⟨I,G,u,b⟩,eq⟩ := search.commonWon other one two l.launch r.launch same.place cx cy sx sy
      (fun t h => (dr t h.1).trans (dl t h.1).symm) target inc
    exact ⟨⟨I,I,G,u,b⟩,eq⟩
  have high := step .ht2 rfl
  have mid := step .ht1 (congrArg Prod.snd high.2)
  have low := step .ht0 (congrArg Prod.snd mid.2)
  refine ⟨top,topPath,congrArg Prod.snd low.2,?_⟩
  intro k
  cases k with
  | ht2 => exact high.1
  | ht1 => exact mid.1
  | ht0 => exact low.1

theorem Receipt.At.upperAndCarryAcross {t : Source V}
    (al : l.At s w m q z) (ar : r.At t v n q y)
    (left : s.Reached D w m z) (right : t.Reached D v n y)
    (hb : Bank.book ⊆ D) (fixedL : DirectGate.Fixed s.menu) (fixedR : DirectGate.Fixed t.menu)
    (packL : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (packR : t.menu.chainPacket = (UpperWalk.undo t.raw t.hash D).packet hb)
    (raw : s.raw = t.raw) (mix : mixed s.raw s.hash = mixed t.raw t.hash)
    (direct : ∀ q, DirectGate.Direct q → t.hash q = s.hash q)
    (classified : ∀ q i, cls q = some i → t.hash q = s.hash q)
    (tl : l.Calls) (tr : r.Calls) (same : l.Shared r) :
    (HT3.nonceValue l.d l.x.p.2.2.2.val = HT3.nonceValue r.d r.x.p.2.2.2.val ∧
      HT3.label l.d l.x.p.2.2.2.val = HT3.label r.d r.x.p.2.2.2.val) ∧
    (∀ j, j < PathWire.topCount (profile l.x.p) →
      PathWire.topNode l.x.p l.d j = PathWire.topNode r.x.p r.d j) ∧
    (result l.x .ht0).2.2 = (result r.x .ht0).2.2 ∧
    ∀ k : Attached.Layer, ∃ (I J : Inputs) (G : Heap),
      Won k I G (l.stop k) ∧ Won k J G (r.stop k) := by
  have dl := al.directReads left.fit hb fixedL
  have dr : r.DirectReads s.hash := fun q h =>
    (ar.directReads right.fit hb fixedR q h).trans (direct q h)
  obtain ⟨cx,sx⟩ := al.setupBuilder left hb packL
  obtain ⟨cy,sy⟩ := ar.setupBuilder right hb packR
  have cy' : CoeffAt r.x.sk s.raw r.x.h := raw.symm ▸ cy
  have sy' : Scheduled s.raw s.hash r.x.h := by
    intro q mem i h
    rw [mix] at mem
    exact (sy q mem i h).trans (classified q i h)
  exact same.upperFields tl tr (al.commonTopAcross ar left right hb packL packR mix)
    dl dr cx cy' sx sy'

theorem Receipt.At.upperAndCarry (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (tl : l.Calls) (tr : r.Calls) (same : l.Shared r) :
    (HT3.nonceValue l.d l.x.p.2.2.2.val = HT3.nonceValue r.d r.x.p.2.2.2.val ∧
      HT3.label l.d l.x.p.2.2.2.val = HT3.label r.d r.x.p.2.2.2.val) ∧
    (∀ j, j < PathWire.topCount (profile l.x.p) →
      PathWire.topNode l.x.p l.d j = PathWire.topNode r.x.p r.d j) ∧
    (result l.x .ht0).2.2 = (result r.x .ht0).2.2 ∧
    ∀ k : Attached.Layer, ∃ (I J : Inputs) (G : Heap),
      Won k I G (l.stop k) ∧ Won k J G (r.stop k) :=
  al.upperAndCarryAcross ar left right hb fixed fixed pack pack rfl rfl
    (fun _ _ => rfl) (fun _ _ _ => rfl) tl tr same

theorem Receipt.At.ownerCarry (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (tl : l.Calls) (tr : r.Calls) (same : l.Shared r) :
    (result l.x .ht0).2.2 = (result r.x .ht0).2.2 :=
  (al.upperAndCarry ar left right hb fixed pack tl tr same).2.2.1

#print axioms Receipt.At.active
#print axioms Receipt.Shared.upperFields
#print axioms Receipt.At.upperAndCarryAcross
#print axioms Receipt.At.upperAndCarry
#print axioms Receipt.At.ownerCarry

theorem paidComparisons (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (cells : s.ReachedPaidCells D) : s.ReachedComparisonsBy D paidReceipt := by
  intro w v m n z y left right q e f l r al ar tl tr pl pr same
  obtain ⟨pl,rl⟩ := pl
  obtain ⟨pr,rr⟩ := pr
  have c := cells w v m n z y left right q e f l r al ar
    (Receipt.callsOf tl) (Receipt.callsOf tr) pl pr same same.row
  obtain ⟨sel,bank⟩ := al.allSelected ar left right hb pack pl pr (al.selectedMarks ar left right hb pack same)
  have dl := al.directReads left.fit hb fixed
  have dr := ar.directReads right.fit hb fixed
  obtain ⟨top,topPath,_,upperHits⟩ := al.upperAndCarry ar left right hb fixed pack
    (Receipt.callsOf tl) (Receipt.callsOf tr) same
  have matched : l.MatchedChoices r := ⟨c.owner,upperHits⟩
  have a : l.RemainingCells r :=
    ⟨al.lowWords ar left.fit right.fit hb rl rr same,c.left,c.right,bank,c.ring,top,topPath,c.ownerPath,matched,sel⟩
  obtain ⟨answer,upper⟩ := same.callbacks dl dr matched.pairs sel
  exact same.compareRemaining a answer upper

theorem Reached.paidCatalog (a : s.Reached D w m z)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (cells : s.ReachedPaidCells D) :
    s.CatalogProof D w m z (s.reachedTableBy D paidReceipt) :=
  a.catalogBy (rule := paidReceipt) a.producePaid (paidComparisons hb fixed pack cells)

#print axioms Receipt.At.allLabels
#print axioms Receipt.At.lowWordsAcross
#print axioms Receipt.At.lowWordsAcross_of_slots
#print axioms Receipt.At.lowWords
#print axioms paidComparisons
#print axioms Reached.paidCatalog
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
