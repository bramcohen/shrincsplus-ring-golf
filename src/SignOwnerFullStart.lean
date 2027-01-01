import SignOwnerHitPath
import OwnerBatchEntry2752

/-! Restart the owner at the physical last leaf, retaining the lists
and first-pass cursors even when an internal frame filled first. -/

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

def lastLeaf (h : Height) := 2*h.count-1

theorem lastLeaf.range (h : Height) :
    1 < lastLeaf h ∧ h.count ≤ lastLeaf h ∧ lastLeaf h < 2*h.count := by
  cases h <;> decide

/-- Mode-one does not require the first-pass waiting/partner invariant
while it visits the frames in reverse order. -/
structure ModeOne (h : Height) (s : MachineState) (d : Nat → Nat) : Prop extends Inventory h s d where
  params : Menu.Parameters s
  base : s.getReg .x2 = 0x18d0
  root : s.getReg .x6 = 0x101040
  pass : s.getReg .x7 = 1
  ports : TopHash.Ports s
  last : s.getReg .x28 = framePtr (lastLeaf h)

structure Second (h : Height) (s : MachineState) (d : Nat → Nat) : Prop extends ModeOne h s d where
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr (lastLeaf h)
  clean : s.getReg .x26 = 0
  phase : ∀ i, 1 ≤ i → i < h.count → Phase s d i

theorem ModeOne.bounds (p : ModeOne h s d) :
    Bounds h s (lastLeaf h) (d (lastLeaf h)) :=
  p.cells _ (Nat.le_of_lt (lastLeaf.range h).1) (lastLeaf.range h).2.2

/-- The next seek sees a non-root leaf with the last owner number.
Even a full last leaf is a legal restart. -/
theorem Second.leaf (p : Second h s d) :
    s.getReg .x4 ≠ s.getReg .x6 ∧ word s (s.getReg .x4) 16 = 0 ∧
    (word s (s.getReg .x4) 40).toNat = h.count-1 ∧
    d (lastLeaf h) + slots s (lastLeaf h) ≤ 616 := by
  have w := width h
  obtain ⟨lo,leaf,hi⟩ := lastLeaf.range h
  obtain ⟨zero,num⟩ := p.bounds.leaf leaf
  rw [p.ptr,p.root]
  refine ⟨Lazy.frame_ne lo (by omega),zero,num.trans ?_,?_⟩
  · unfold lastLeaf
    omega
  · obtain ⟨cap,le,endCap,lim⟩ := p.bounds.capacity
    have := lim leaf
    have := p.bounds.count
    unfold slots
    omega

theorem Saturated.restart (sat : Saturated h s d i) (clean : s.getReg .x26 = 0)
    (back : OwnerBatch.Restarted h.seek s t) : Second h t d := by
  have p := sat.ready
  have v := p.active
  have same : HeapKept s t := fun _ _ => congrFun back.mem _
  refine ⟨⟨v.toInventory.kept back.mem,
    p.params.keep (fun _ _ => congrFun back.mem _) (congrFun back.mem _),
    (back.regs _ (by decide)).trans v.base,(back.regs _ (by decide)).trans v.root,
    back.mode,⟨(back.regs _ (by decide)).trans v.ports.mode,
      (back.regs _ (by decide)).trans v.ports.src,(back.regs _ (by decide)).trans v.ports.bytes,
      (back.regs _ (by decide)).trans v.ports.dst,(back.regs _ (by decide)).trans v.ports.radix⟩,
    (back.regs _ (by decide)).trans p.last⟩,back.pc,back.frame.trans p.last,
    (back.regs _ (by decide)).trans clean,?_⟩
  intro j lo hi
  have := width h
  exact (p.phase j lo hi (by omega)).move (by omega)
    (congrFun back.mem _) (fun _ lt => same.first lt) (fun _ _ => rfl)

#print axioms Second.leaf
#print axioms Saturated.restart
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
