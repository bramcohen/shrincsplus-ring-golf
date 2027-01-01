import SignLogCapChildValueQuarter2752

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

open PairOrder (atPair)

def halfStart (a : Atom → Ans) (load : Inputs) (j : Nat) (lt : j < 128) (i : Nat) :=
  menuDec (a (.ring 0 ⟨j,by omega⟩ 7 0
    (quarterOut a load ⟨2*j,by omega⟩ (atPair i).1)
    (quarterOut a load ⟨2*j+1,by omega⟩ (atPair i).2)))

def halfOut (a : Atom → Ans) (load : Inputs) (j : Nat) (lt : j < 128) (i : Nat) :=
  links a 0 ⟨j,by omega⟩ (halfStart a load j lt i)

theorem halfRun (load : Inputs) (j : Nat) (lt : j < 128) (hn : n ≤ 25) :
    Gives ((half n).build ((halfAt load j lt).run.trans e)).tree z n
      (halfOut (z ∘ e) load j lt) := by
  let site : Fin 256 := ⟨j,by omega⟩
  let left := quarterAt load ⟨2*j,by omega⟩
  let right := quarterAt load ⟨2*j+1,by omega⟩
  let pair : (Endpoint × Endpoint) ↪ Atom :=
    ⟨fun a => .ring 0 site 7 0 a.1 a.2,by rintro ⟨x,y⟩ ⟨u,v⟩ eq; cases eq; rfl⟩
  let head := (left.glue right).addSite (by decide) pair (fun _ => rfl) (fun _ => rfl)
  have L : lhs (lhs (head.run.trans e)) = left.run.trans e := rfl
  have R : rhs (lhs (head.run.trans e)) = right.run.trans e := rfl
  have l := quarterRun (e := e) (z := z) load ⟨2*j,by omega⟩
  have r := quarterRun (e := e) (z := z) load ⟨2*j+1,by omega⟩
  dsimp only [left] at L
  dsimp only [right] at R
  rw [← L] at l
  rw [← R] at r
  have a : Gives ((square quarter n menuDec menu_low).build (head.run.trans e)).tree z n
      (halfStart (z ∘ e) load j lt) :=
    squareRun quarter n menuDec menu_low (head.run.trans e) (m := 5) (by decide) hn l r
  exact finishRun (square quarter n menuDec menu_low) rfl
    (by rw [Shape.extra,if_pos rfl]) 0 site rfl rfl head (by decide) a

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end
