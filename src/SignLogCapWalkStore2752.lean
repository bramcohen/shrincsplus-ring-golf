import SignLogCapChildFrames2752
import SignLogCapWalkPool2752

/-! Store invariant without a label oracle. A frame update concerns
the row controls, while Slots concerns only occupied links.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (Static Ready childLayout remaining)
open LogHeads.Bucket.Site (ChildReady)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

structure Store (h : Height) (s : MachineState) (c : Nat → Nat) : Prop where
  placed : Heap.Placed (childLayout h) h s c
  fields : Static h s
  slots : Slots (AtDepth (childLayout h) c (remaining h)) s

variable {h : Height} {s t : MachineState} {c : Nat → Nat} {j i : Nat}

theorem Store.start (a : Signer.Scan.Stores.Owner.LogRows.Ready h s t) (pc : s.pc = h.entry)
    (run : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) :
    Store h t (fun _ => 0) :=
  ⟨a.placed,a.staticData pc run,Slots.empty _ _ _⟩

theorem Store.save (a : Store h s c) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (room : c j < (childLayout h).cap j) (u : Heap.Update s t j 1)
    (next : Slots (AtDepth (childLayout h) (bump c j) (remaining h)) t) :
    Store h t (bump c j) := by
  have inc := a.placed.toInventory.append u (by omega) hi (a.placed.room lo hi room)
  have eq : Heap.bump c j 1 = bump c j := by
    funext r
    simp only [Heap.bump,bump]
    split <;> simp
  rw [eq] at inc
  exact ⟨a.placed.move inc u,a.fields.move u.bound u.keep,next⟩

theorem Store.pair (a : Store h s c) (lo : 2 ≤ j) (hi : j < h.count)
    (ptr : s.getReg .x4 = framePtr j) (root : s.getReg .x6 = 0x101040)
    (ready : ChildReady s) (room : c j < (childLayout h).cap j)
    (left : AtDepth (childLayout h) c (remaining h) i (s.getReg .x17))
    (right : AtDepth (childLayout h) c (remaining h) i (s.getReg .x18)) :
    TopHash.PairReady s ∧ HT3.Matched.Table s (c j) (LogRows.parentMod h j) := by
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have span (p : Word) (e : Signer.Scan.Stores.OwnerOffer.Entry p) : TopHash.Span p 16 := by
    unfold Signer.Scan.Stores.OwnerOffer.Entry at e
    constructor <;> try unfold MEMORY_BYTES
    all_goals omega
  refine ⟨⟨⟨ready.hash,ready.src,ready.len,ready.dst,ready.radix⟩,?_,?_,
    span _ (a.slots.valid _ _ left),span _ (a.slots.valid _ _ right)⟩,
    a.fields.table a.placed lo hi ptr room⟩
  · rw [ptr,root]
    exact Lazy.frame_ne lo small
  · rw [ptr]
    exact ⟨by rw [Lazy.frame_nat small]; omega,(Lazy.frame_span small).2,(Lazy.frame_span small).1⟩

#print axioms Store.start
#print axioms Store.save
#print axioms Store.pair
end Alias29.U2752.LogCap.OwnerWalk
