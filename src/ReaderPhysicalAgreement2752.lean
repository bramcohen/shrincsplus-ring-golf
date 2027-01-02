import ReaderPhysicalTransport2752

/-! ReaderPhysicalTransport2752.md. Transport both the list and the selected element. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf _root_.Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM (Away)
open Uniform2754.Calls.Wire (widen)
open Physical (packed Slot)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] Bank.book

variable {p z : P} {D : Finset Query} {q g : Hash} {sk : SecretKey}

theorem Snapshot.fillHeader (r : Snapshot z) (o : Owner z) (t : Fin 6) (i : Rank z t) :
    (r.readFill o t i).header = r.header := by
  unfold readFill
  split <;> rfl

theorem physicalHeaderAt (pick : PointerChoice z) (o : Owner z) (t : Fin 6) (i : Rank z t)
    (mem : i ∈ (physicalBlock sk D q z pick).live o t) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header z ((physicalBlock sk D q z pick).fill o t i).header := by
  by_cases ex : ∃ r, retainedAt sk D q z r
  · obtain ⟨_,_,real,_⟩ := ex.choose_spec
    rw [physicalBlock,Block.ofRetained,dif_pos ex]
    change _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header z (ex.choose.readFill o t i).header
    rw [Snapshot.fillHeader]
    exact real.1
  · rw [physicalBlock,Block.ofRetained,dif_neg ex] at mem
    exact False.elim (Finset.notMem_empty i mem)

theorem Block.liveLabels (b : Block z) (hb : Bank.book ⊆ D) (same : LocalReads D z q g)
    (tag : ∀ o t i, i ∈ b.live o t → _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header z (b.fill o t i).header)
    (o : Owner z) (t : Fin 6) (d : Fin 8) :
    b.values q o t d = b.values g o t d ∧ b.selected q o t d = b.selected g o t d := by
  have labels (i : Rank z t) (hi : i ∈ b.live o t) :
      (b.fill o t i).label q (7-d.val) = (b.fill o t i).label g (7-d.val) := by
    unfold Fill.label
    rw [replayAt hb same (tag o t i hi) (7-d.val) (by omega)]
  constructor
  · exact List.map_congr_left fun i hi => labels i (Finset.mem_toList.mp hi)
  · unfold selected
    cases e : b.chosen o t with
    | none => rfl
    | some i =>
      change (if i ∈ b.live o t then some ((b.fill o t i).label q (7-d.val)) else none) =
        (if i ∈ b.live o t then some ((b.fill o t i).label g (7-d.val)) else none)
      by_cases hi : i ∈ b.live o t
      · rw [if_pos hi,if_pos hi,labels i hi]
      · rw [if_neg hi,if_neg hi]

def physicalBlocks (sk : SecretKey) (D : Finset Query) (q : Hash) (pick : ∀ p, PointerChoice p)
    (z : P) := physicalBlock sk D q z (pick z)

theorem physicalAgrees (hb : Bank.book ⊆ D) (pick : ∀ p, PointerChoice p)
    (u : Block.Requests q (physicalBlocks sk D q pick))
    (v : Block.Requests g (physicalBlocks sk D g pick))
    {h k : Installed.Supplier.Hide} (ne : z ≠ p)
    (agree : ∀ a ∈ D, Away p a → q a = g a)
    (hid : ∀ s : Slot, s.p = widen (packed z) → ∀ es, h es s ↔ k es s) :
    Installed.Supplier.Agrees z (Block.cache q (physicalBlocks sk D q pick) u)
      (Block.cache g (physicalBlocks sk D g pick) v) h k := by
  have eq : physicalBlocks sk D q pick z = physicalBlocks sk D g pick z :=
    physicalBlock_off (pick z) ne agree
  have both := Block.liveLabels (physicalBlocks sk D q pick z) hb (readsOff ne agree)
    (physicalHeaderAt (sk := sk) (D := D) (q := q) (pick z))
  refine Block.agrees q _ u v ?_ ?_ ?_ hid
  · rw [eq]
  · intro o t d
    rw [← eq]
    exact (both o t d).1
  · intro o t d
    rw [← eq]
    exact (both o t d).2

#print axioms Snapshot.fillHeader
#print axioms physicalHeaderAt
#print axioms Block.liveLabels
#print axioms physicalAgrees
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
