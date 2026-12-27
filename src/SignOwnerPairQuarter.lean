import SignOwnerPairEndpoints

/-! Statement and proofs; built by the lead before landing.

The first pair visits two menus. The quarter pointers preserved after the first menu call of owner
zero, and those preserved after the second menu call of owner one, both hold at the final draw
state of the pair, on either outcome of the comparison. The second visit keeps the menu of owner
zero because it visits owner one. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

theorem AfterPair.menu_quarters (c : AfterPair A old decoded p n b q s v t) :
    ∃ w₁ w₂ z u, FirstTrace A old decoded p n b q s v w₁ ∧
      Second A old decoded p n b q s v w₂ ∧
      OwnerMenu.Result q z u w₂ (Route.height p).tip (Route.height p).secondFrame
        (Route.height p).secondList 0 ∧
      (∀ {i k : Nat} {x y : Word}, i < 2 → k < 25 →
        Signer.MenuMiss.Points 0 i k w₁ x y → Signer.MenuMiss.Points 0 i k t x y) ∧
      (∀ {i k : Nat} {x y : Word}, i < 2 → k < 25 →
        Signer.MenuMiss.Points 1 i k w₂ x y → Signer.MenuMiss.Points 1 i k t x y) := by
  obtain ⟨w₂,sec,H⟩ := c.second_points
  obtain ⟨w₁,z,u,first,_,visit,out,_⟩ := sec.trace
  refine ⟨w₁,w₂,z,u,first,sec,out,?_,?_⟩
  · intro i k x y hi hk pt
    exact H (by omega) hi hk
      (visit.points_after out (by omega) hi hk (by rw [visit.adjacent.number]; decide) pt)
  · intro i k x y hi hk pt
    exact H (by omega) hi hk pt

#print axioms AfterPair.menu_quarters
end Alias29.U2752.Signer.Scan.Attached.Route
