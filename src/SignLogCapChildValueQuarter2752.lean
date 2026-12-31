import SignLogCapChildValueChain2752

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

def seedValue (a : Atom → Ans) (load : Inputs) (j : Fin 256) (i : Nat) :=
  menuDec (a (.ring 1 j 7 ⟨i%5,by omega⟩ (load j).1 (load j).2))

def quarterOut (a : Atom → Ans) (load : Inputs) (j : Fin 256) (i : Nat) :=
  links a 1 j (seedValue a load j i)

theorem quarterRun (load : Inputs) (j : Fin 256) :
    Gives (quarter.build ((quarterAt load j).run.trans e)).tree z 5
      (quarterOut (z ∘ e) load j) := by
  let first : Named (Fin 5) j.val 1 0 :=
    { run := ⟨fun k => .ring 1 j 7 k (load j).1 (load j).2,by intro x y eq; cases eq; rfl⟩
      span := fun _ => ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
      bound := fun _ => Nat.le_refl _ }
  have a : Gives ((Kit.single 5 menuDec menu_low).build (first.run.trans e)).tree z 5
      (seedValue (z ∘ e) load j) := single _ _
  exact finishRun (Kit.single 5 menuDec menu_low) rfl rfl 1 j rfl rfl first (by decide) a

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end
