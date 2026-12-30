import SignLogCapMenuRekey2752
import SignLogCapChildAfter2752

/-! See docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.Lower (children)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem appendFrozen (call : Insertion P l p c b j y s) (pool : Pool P)
    (cell : LinkCell P d) (ins : Inserted (.owner l) s t d) :
    Frozen s (raised ((Site.owner l).returned t)) := by
  have low := (pool.link cell).1
  have high := (pool.link cell).2.1
  intro z hz
  apply ins.keepChild call.node
  · intro eq
    rw [eq] at hz
    omega
  · intro eq
    rw [eq] at hz
    cases l <;> cases b <;> exact absurd hz (by decide)

theorem afterMenu {h : Hash} (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w)
    (menu : MenuSame (raised ((Site.owner l).returned t)) w)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry) :
    Frozen (rebase entry w) w ∧ CacheOK h (rebase entry w) w ∧
      Signer.OwnerMenu.Choices (rebase entry w) ∧
      (Frozen entry w ↔ w.getMem 0x18f8 = entry.getMem 0x18f8) := by
  have same := (MenuSame.ofFrozen (appendFrozen call pool cell ins)).trans menu
  have ok := (afterFrame call pool cell ins fixed cache).1
  have patch := MenuSame.patch entry w
  exact ⟨(frozen_iff fr).mp same,patch.transport ok,MenuSame.choices choices patch,
    frozen_counter fr same⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
