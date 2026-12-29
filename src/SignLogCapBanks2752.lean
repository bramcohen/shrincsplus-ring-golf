import SignLogCapReach2752
import SignLogCapBankBase2752

/-! See docs/reduction/SignLogCapBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field draw other loc stateAddr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {z : Site} {base : Word} {tag : RowLabel → Fin 128}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word} {xs : List RowLabel}
    {y : RowLabel} {b : Bool}

theorem Bank.move (a : Bank z s base tag ps ends xs) (mem : FixedFrom z.floorAddr s t) :
    Bank z t base tag ps ends xs :=
  ⟨⟨fun i => fixed_contents (a.dir.contents i) mem (a.high i) (a.room i),
    a.dir.apart⟩,a.high,a.room⟩

theorem Bank.raised (a : Bank z s base tag ps ends xs) :
    Bank z (Site.raised s) base tag ps ends xs :=
  a.move (fun _ _ => rfl)

theorem Bank.after (a : Bank z s base tag ps ends xs) (keep : Protected z s t)
    (root : s.getReg .x4 = z.rootAddr) (exit : Advanced z t u) :
    Bank z u base tag ps ends xs := by
  apply a.move
  intro q hq
  have safe : z.safe q := by
    cases z <;> simp only [floorAddr,Site.safe] at hq ⊢ <;> omega
  have ne : q ≠ z.rootAddr+24 := by
    intro eq
    rw [eq] at hq
    cases z <;> simp only [floorAddr,rootAddr] at hq <;> exact absurd hq (by decide)
  have addr : stateAddr t = z.rootAddr+24 := congrArg (· + 24) (keep.node.trans root)
  exact (exit.keep q (by rw [addr]; exact ne)).trans (keep.keep q safe ne)

end Alias29.U2752.LogHeads.Bucket.Site
