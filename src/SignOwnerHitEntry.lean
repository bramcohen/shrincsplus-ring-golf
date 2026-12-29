import SignOwnerSeekRoute
import SignOwnerBatchRoot

/-! A root hit already fixes both child addresses. Recover the full
32-byte entry spans, then take the root-equal instruction to the owner
offer with all registers and memory unchanged. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word loc Kept)
open Lazy (source peer frame_nat)
open Attached.Route (WalkFrame OwnerInputs)
open OwnerOffer
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u v w : MachineState} {i j k n m r : Nat}
  {d : Nat → Nat} {q : Hash} {a : BitVec 256}

def treeOf : Height → Tree
  | .four => .four
  | .five => .five
  | .six => .six

theorem tree_seek (h : Height) : (treeOf h).seek = h.seek := by cases h <;> rfl
theorem tree_link (h : Height) : (treeOf h).link = h.link := by cases h <;> rfl

def offer (h : Height) (s : MachineState) := s.setPC (treeOf h).base

/-- The first scan starts at zero. A later root hit can be on a
suffix of the same row, after one or more earlier offers. -/
structure RootHit (h : Height) (t : MachineState) (d : Nat → Nat) : Prop where
  ready : Prepared h t d 0
  pc : t.pc = loc h.seek 90
  ptr : t.getReg .x4 = framePtr 1
  pair : ∃ s n k i, Lazy.Row s 1 n k ∧ Lazy.Hit h s t 1 n k i ∧ Drawn d 1 n

def Outcome (h : Height) (t : MachineState) (d : Nat → Nat) :=
  (∃ i, Saturated h t d i) ∨ RootHit h t d

theorem outcome (a : Exit h t d) : Outcome h t d := by
  rcases a with stop|x
  · exact .inl stop
  obtain ⟨s,n,i,row,hit,draw⟩ := x.pair
  exact .inr ⟨x.ready,x.pc,x.ptr,s,n,0,i,row,hit,draw⟩

theorem RootHit.branch (x : RootHit h s d) : Steps image s 1 1 (offer h s) := by
  have eq : s.getReg .x4 = s.getReg .x6 := x.ptr.trans x.ready.active.root.symm
  have run := OwnerMatched.root (.owner h.site) x.pc eq
  have dst := Callback.batch_offer (treeOf h)
  rw [tree_seek] at dst
  rw [dst] at run
  exact run

theorem RootHit.pending (x : RootHit h t d) : ∃ n k, Pending t d 1 n k := by
  obtain ⟨s,n,k,i,row,hit,draw⟩ := x.pair
  obtain ⟨next,saved⟩ := hit.saved row
  exact ⟨_,_,draw,next.step,saved,next.seen⟩

private theorem entry (v : Active h t d) (f : Lazy.Change s t 1)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (lt : k < d j) : Entry (Lazy.record s j k) := by
  have b := v.cells j lo hi
  have ok := b.records (r := d j) le_rfl
  have low := b.low
  have high := b.size.trans b.high
  have len := b.count
  have align := b.align
  have addr : (Lazy.record s j k).toNat = beginAt t j + 32*k := by
    have small := width h
    rw [Lazy.record,← f.first (by decide) (by omega)]
    exact ok.addr lt.le
  unfold Entry
  omega

theorem RootHit.valid (x : RootHit h t d) : Pair (regs t) := by
  obtain ⟨s,n,k,i,row,hit,draw⟩ := x.pair
  have hi : 1 < h.count := by cases h <;> decide
  have drawn : Entry (Lazy.drawn s 1 n) :=
    entry x.ready.active hit.toChange (by unfold source; omega) (by unfold source; omega)
      (by rw [draw.fromCount]; omega)
  have other : Entry (Lazy.partner s 1 n (k+i)) :=
    entry x.ready.active hit.toChange (by unfold peer; omega) (by unfold peer; omega)
      (by rw [draw.otherCount]; exact hit.bound)
  change Entry (t.getReg .x17) ∧ Entry (t.getReg .x18)
  rw [hit.lo,hit.hi,Lazy.left,Lazy.right]
  split
  · exact ⟨drawn,other⟩
  · exact ⟨other,drawn⟩

#print axioms RootHit.branch
#print axioms RootHit.pending
#print axioms RootHit.valid
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
