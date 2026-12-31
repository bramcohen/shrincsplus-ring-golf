import SignLogOwnerResumeScan2752
import SignLogOwnerRootTag2752

/-! Start a paired scan from a common live supplier and the opposite
bucket table. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (PairedInventory headPtr)
open Stores.Owner.LogRows
open Stores.OwnerOffer (Entry)
open PathWire (Occupied)
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Scan (saved)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {d : Height} {c : Nat → Nat} {j : Nat} {p : Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

structure Supply (d : Height) (s : MachineState) (j : Nat) (p : Word) : Prop where
  pc : s.pc = d.seek+152
  root : s.getReg .x4 = 0x101040
  parent : s.getReg .x6 = 0x101040
  child : s.getReg .x8 = framePtr j
  source : s.getReg .x20 = p
  tag : Tagged s p
  start : saved s = 0

theorem Supply.ready (a : Supply d s j p) (hj : j < 128) (e : Entry p) : AtScan d s := by
  have span : TopSeek.Span p 32 := ⟨e.2.2,e.2.1.trans (by decide)⟩
  refine ⟨a.pc,a.root,rfl,?_,?_,?_,?_⟩
  · change accessValid (s.getReg .x20 + 24) 4 = true
    rw [a.source]
    exact span.load 24 (by decide) (by decide)
  · exact a.root.trans a.parent.symm
  · change accessValid (s.getReg .x4 + 28) 4 = true
    rw [a.root]
    decide
  · intro _
    change accessValid (s.getReg .x8 + 8) 4 = true
    rw [a.child]
    exact (Stores.Owner.Lazy.frame_span hj).load 8 (by decide) (by decide)

theorem first_scan (h : Hash) (frames : PairedInventory d c s t)
    (l : Supply d s j p) (r : Supply d t j p) (hj : j < 128)
    (used : Occupied d c s p) (same : headPtr t j = headPtr s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, Occupied d c s x) :
    ∃ u v, AfterScan h d c s t u v (items (rootTag (s.getMem p))) (ends (rootTag (s.getMem p))) := by
  have e := used.entry frames.left
  obtain ⟨x,y⟩ := common_tag frames.live used l.tag r.tag l.source r.source
  let k := rootTag (s.getMem p)
  have right := table.right k
  rw [← same] at right
  exact resume_scan h frames (l.ready hj e) (r.ready hj e)
    (scan_at hj l.child l.start x (table.left k)) (scan_at hj r.child r.start y right) (live k)

#print axioms Supply.ready
#print axioms first_scan
end Alias29.U2752.SignerLog.Scan.TargetStages
