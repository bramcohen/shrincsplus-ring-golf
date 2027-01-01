import SignLogCapChildEntryContext2752

/-! See docs/reduction/SignLogCapChildEntry2752.md and SignLogAtRequest2752.md, section 5.1, and
docs/reduction/SignLogRingComparison2752.md on the row copy. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages (RingFields AtSelect)
open OwnerFinish (fixed_triples)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {r s t u : MachineState} {k : Fin 4} {h : Height} {d : Nat}

structure CopyBounds (k : Fin 4) (r : MachineState) : Prop where
  guard : (r.getMem (8192+16) ++ (r.getMem (8192+8) ++ r.getMem 8192)).toNat < OwnerFinish.capacity k 1
  sibling : ∀ i, i < 44 → (r.getMem (Row2.src 8288 i + 16) ++
    (r.getMem (Row2.src 8288 i + 8) ++ r.getMem (Row2.src 8288 i))).toNat < OwnerFinish.capacity k (4+i)

theorem copiedFields (bounds : CopyBounds k r) (out : Row2.Output r s d) : RingFields k s := by
  intro i hi
  rcases hi with rfl|⟨lo,hi⟩
  · rw [Stores.Menu.guard_triple out.field]
    exact bounds.guard
  · have e := Stores.Menu.sibling_triple out.sibling (i := i-4) (by omega)
    have b := bounds.sibling (i-4) (by omega)
    rw [show 4+(i-4) = i by omega] at e b
    rw [e]
    exact b

theorem dispatchFields (ring : RingFields k s) (sel : AtSelect h s u)
    (out : Dispatched h u t) : RingFields k t := by
  obtain ⟨w,tree,_,_,_,_,mem⟩ := out.tree
  intro i hi
  have e := fixed_triples (s := s) (t := t) (fun x hx =>
    (tree.frame x ⟨by rintro rfl; exact absurd hx (by decide),by omega,by omega⟩
        (by unfold Beyond; omega)).trans
      ((mem x (by rintro rfl; exact absurd hx (by decide))).trans (sel.inputs x (by omega))))
    i (by omega) (by omega) (by omega)
  rw [e]
  exact ring i hi

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
