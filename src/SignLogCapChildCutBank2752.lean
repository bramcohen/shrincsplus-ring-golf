import SignLogCapChildCutLinks2752

/-! See docs/reduction/SignLogCapBankFreeze2752.md and the root cut in
docs/reduction/SignLogCapChildInsert2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open Signer.Scan.PathWire (profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Alias29.U2752.LogHeads.Append (pointer)
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {s t : MachineState} {A : Word → Prop} {l : Tree} {p : Place}
    {b : Bool} {H i : Nat} {L : Layout H} {xs : List RowLabel}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem PairMemory.bankPtr (same : PairMemory s t) (l : Tree) (b : Bool) :
    pointer t ((Site.owner l).childFrame b+8) =
      pointer s ((Site.owner l).childFrame b+8) := by
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,same.frames _
    (by cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]

theorem PairMemory.bank (same : PairMemory s t)
    (a : Planted L.occupiedSpace l p s b xs (L.limit i) ps ends)
    (hi : 2 ≤ i) (cap : L.cap i = 12250)
    (slot : L.occupiedSpace (TopHash.slot s)) (sub : ∀ x, A x → L.occupiedSpace x)
    (newSlot : ¬ A (TopHash.slot s))
    (trees : ∀ k, ∀ w ∈ ps k, Allocated A s (top (Signer.Scan.PathWire.owner (profile p))) w) :
    Planted L.occupiedSpace l p t b xs (L.limit i) ps ends ∧
      ∀ k, ends k ≠ TopHash.slot s+28 := by
  have prior (x : Word) (hx : A x) :
      Entry x ∧ (x.toNat+32 ≤ (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat+32 ≤ x.toNat) := by
    refine ⟨L.pool.entry x (sub x hx),?_⟩
    exact (L.pool.separate x (sub x hx) _ slot).resolve_left (fun e => newSlot (e ▸ hx))
  have heads := fun k => same.headCell L hi cap k slot
  constructor
  · refine a.freeze (same.treeFrame prior) sub trees (same.bankPtr l b)
      (fun k => (heads k).1) ?_
    intro k w hw
    have h := prior w (trees k w hw).root
    exact same.tail h.1 h.2
  · intro k
    apply terminalApart (a.bank.dir.contents k).chain (heads k).2
    intro w hw e
    exact newSlot (e ▸ (trees k w hw).root)

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
