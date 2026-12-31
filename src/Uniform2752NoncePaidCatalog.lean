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
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept)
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

def paidReceipt : ReceiptRule := fun _ _ _ l => PaidKept l.x

structure Receipt.PaidCells (l r : Receipt) : Prop where
  saved : ∀ j, j = 1 ∨ 4 ≤ j ∧ j < 48 → threeWords l.v r.v (addr j)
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

theorem paidComparisons (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (cells : s.ReachedPaidCells D) : s.ReachedComparisonsBy D paidReceipt := by
  intro w v m n z y left right q e f l r al ar tl tr pl pr same
  have c := cells w v m n z y left right q e f l r al ar
    (Receipt.callsOf tl) (Receipt.callsOf tr) pl pr same same.row
  obtain ⟨sel,bank⟩ := al.allSelected ar left right hb pack pl pr (al.selectedMarks ar left right hb pack same)
  have dl := al.directReads left.fit hb fixed
  have dr := ar.directReads right.fit hb fixed
  have pass : evalWithAnswerFn l.x.h (Top.fullPass (inputLeaves l.x.h l.x.sk)) =
      evalWithAnswerFn r.x.h (Top.fullPass (inputLeaves r.x.h r.x.sk)) := by
    unfold inputLeaves
    rw [al.commonTop ar left right hb pack]
    exact TopReplay.passRead _ _ _ (fun t h => (dl t h).trans (dr t h).symm)
  obtain ⟨top,topPath⟩ := topFields l.launch r.launch same.place pass
  have target : l.mid.getMem 0x18f0 = r.mid.getMem 0x18f0 := by
    rw [l.launch.top.target,r.launch.top.target,top.2]
  have matched : l.MatchedChoices r := by
    refine ⟨c.owner,?_⟩
    obtain ⟨cx,sx⟩ := al.setupBuilder left hb pack
    obtain ⟨cy,sy⟩ := ar.setupBuilder right hb pack
    have step (k : Attached.Layer) (inc : input l.x k = input r.x k) :
        (∃ (I J : Inputs) (G : Heap), Won k I G (l.stop k) ∧ Won k J G (r.stop k)) ∧
          (result l.x k).2 = (result r.x k).2 := by
      obtain ⟨_,_,search,one,_⟩ := Receipt.callsOf tl k
      obtain ⟨_,_,other,two,_⟩ := Receipt.callsOf tr k
      obtain ⟨⟨I,G,u,b⟩,eq⟩ := search.commonWon other one two l.launch r.launch same.place cx cy sx sy
        (fun t h => (dr t h.1).trans (dl t h.1).symm) target inc
      exact ⟨⟨I,I,G,u,b⟩,eq⟩
    have high := step .ht2 rfl
    have mid := step .ht1 (congrArg Prod.snd high.2)
    have low := step .ht0 (congrArg Prod.snd mid.2)
    intro k
    cases k with
    | ht2 => exact high.1
    | ht1 => exact mid.1
    | ht0 => exact low.1
  have a : l.RemainingCells r :=
    ⟨c.saved,c.left,c.right,bank,c.ring,top,topPath,c.ownerPath,matched,sel⟩
  obtain ⟨answer,upper⟩ := same.callbacks dl dr matched.pairs sel
  exact same.compareRemaining a answer upper

theorem Reached.paidCatalog (a : s.Reached D w m z)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (cells : s.ReachedPaidCells D) :
    s.CatalogProof D w m z (s.reachedTableBy D paidReceipt) :=
  a.catalogBy (rule := paidReceipt) a.producePaid (paidComparisons hb fixed pack cells)

#print axioms paidComparisons
#print axioms Reached.paidCatalog
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
