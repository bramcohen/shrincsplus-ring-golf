import SignOwnerJoinedPoints
import SignOwnerDrawPoints
import SignMenuRouteComparison

/-! Statement and proofs; built by the lead before landing.

After the first pair the walk has compared the first two menus at one `Second` endpoint, optionally
inserted the joined parent record, and drawn the next seek. Every preserved quarter pointer of a half
of a menu that holds at the `Second` endpoint holds at the final draw state, on either outcome of
the comparison. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place Mark)
open Stores
open Owner (Height)
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

theorem AfterPair.second_points (r : AfterPair A old decoded p n b q s v t) :
    ∃ w, Second A old decoded p n b q s v w ∧
      ∀ {o i k : Nat} {x y : Word}, o < 64 → i < 2 → k < 25 →
        Signer.MenuMiss.Points o i k w x y → Signer.MenuMiss.Points o i k t x y := by
  obtain ⟨m,pair,draw⟩ := r.previous
  rcases pair.outcome with ⟨comp,_⟩|⟨w2,k2,comp,_,_,_,joined⟩
  · obtain ⟨w,sec,_,cmp,_⟩ := comp.trace
    exact ⟨w,sec,fun ho hi hk pt => draw.points ho hi hk (cmp.points ho hi hk pt)⟩
  · obtain ⟨w,sec,_,cmp,_⟩ := comp.trace
    exact ⟨w,sec,fun ho hi hk pt =>
      draw.points ho hi hk (joined.points ho hi hk (cmp.points ho hi hk pt))⟩

#print axioms AfterPair.second_points
end Alias29.U2752.Signer.Scan.Attached.Route
