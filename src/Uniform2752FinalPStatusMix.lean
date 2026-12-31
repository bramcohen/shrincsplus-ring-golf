import Uniform2754ChainDetailedRoot
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
def statusToMix {H : Type} [Fintype H] [DecidableEq H] (j : ℕ) (g : H → Paired.Status) :
    Mix.State :=
 ChainDetailed.state (fun h => kind j (g h))
abbrev OrdStatus (j : ℕ) : Type := Option (Unit ⊕ (Fin j × Fin 4 × Bool))
def OrdStatus.toStatus {j : ℕ} : OrdStatus j → Paired.Status
 | none => .centered
 | some (Sum.inl ()) => .pending
 | some (Sum.inr (a, i, r2)) => .released a.val i.val (if r2 then 2 else 1) true
theorem OrdStatus.ordinary {j : ℕ} (o : OrdStatus j) :
  Paired.ChainHistory.ordinary o.toStatus := by
 cases o with
 | none => trivial
 | some s =>
   cases s with
   | inl _ => trivial
   | inr p =>
     rcases p with ⟨a, i, r2⟩
     cases r2 <;> simp [OrdStatus.toStatus, Paired.ChainHistory.ordinary]
#print axioms OrdStatus.ordinary
end
end Uniform2754.ChainDetailed.Product
