import SignLogCapMenuReturn2752
import SignLogCapChildNextItem2752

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

theorem afterReady {h : Hash} (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w)
    (menu : MenuSame (raised ((Site.owner l).returned t)) w)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry) :
    Pick (.owner l) w (!b) (j + if b then 0 else 1) ∧
    Append.pointer w ((Site.owner l).childFrame b + 4) = (Site.owner l).itemPtr w b (j+1) ∧
    Frozen (rebase entry w) w ∧ CacheOK h (rebase entry w) w ∧
    Signer.OwnerMenu.Choices (rebase entry w) ∧
    (∀ i z, Held P s i z → Held P w i z) ∧
    (∀ z : Word, 0x101000 ≤ z.toNat → z.toNat < 0x104000 →
      z ≠ (Site.owner l).rootAddr+24 → z ≠ (Site.owner l).childFrame b →
      w.getMem z = s.getMem z) := by
  obtain ⟨fw,cw,ch,_⟩ := afterMenu call pool cell ins fixed menu cache fr choices
  exact ⟨afterPick call pool cell ins out,afterCount call pool cell ins out,fw,cw,ch,
    (afterFrame call pool cell ins fixed cache).2.2,afterKeep call pool cell ins out⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
