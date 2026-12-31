import SignLogCapChildValueSite2752
import SignLogCapChildTreeLeaves2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {Q V : Type} {e : Atom ↪ Q} {z : Q → Ans} {s : Shape} {m n : Nat}

variable {j : Nat}

theorem squareTip (load : Inputs) (hj : j < 64) (hm : m ≤ 25) (hn : n ≤ m*m) :
    Gives ((square (half m) n wideDec wide_low).build ((tipAt load j hj).run.trans e)).tree z n
      (fun i => widen (resultAt (z ∘ e) load j hj i)) := by
  have l : lhs (lhs ((tipAt load j hj).run.trans e)) =
      (halfAt load (2*j) (by omega)).run.trans e :=
    congrArg (fun a => Function.Embedding.trans a e) (tipLeft load hj)
  have r : rhs (lhs ((tipAt load j hj).run.trans e)) =
      (halfAt load (2*j+1) (by omega)).run.trans e :=
    congrArg (fun a => Function.Embedding.trans a e) (tipRight load hj)
  have a := halfRun (e := e) (z := z) load (2*j) (by omega) hm
  have b := halfRun (e := e) (z := z) load (2*j+1) (by omega) hm
  rw [← l] at a
  rw [← r] at b
  exact squareRun (half m) n wideDec wide_low ((tipAt load j hj).run.trans e) hm hn a b

theorem tipRun (load : Inputs) (hj : j < 64) (hm : m ≤ 25) (hn : n ≤ m*m) :
    Gives ((tip m n).build ((tipAt load j hj).run.trans e)).tree z n
      (resultAt (z ∘ e) load j hj) := by
  intro xs hit
  change (((square (half m) n wideDec wide_low).build
    ((tipAt load j hj).run.trans e)).tree.evalPhys z).map (List.map shrink) = some xs at hit
  obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  have view := (squareTip load hj hm hn ys ok).map shrink
  simp only [shrink_widen] at view
  exact view

theorem evaluated (h : Height) (load : Inputs) (hj : j < 64) :
    Gives (FixedTree.tipTree h load e j hj) z (FixedTree.tips h)
      (resultAt (z ∘ e) load j hj) :=
  tipRun (m := FixedTree.halves h) load hj (by cases h <;> decide) (by cases h <;> decide)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end
