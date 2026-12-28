import SignOwnerThirdMenuPoints
import SignMenuTipLinks

/-! Statement and proofs; built by the lead before landing.

The quarter pointers preserved at the return of the third menu call, for any owner including the
one just visited, hold at the final state: the dispatch, the optional insertion of the joined
record and the draw leave the menus alone. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.returned_points (a : AfterThird A old d p n b q s v t u y k)
    {o i k' : Nat} {x z : Word} (ho : o < 64) (hi : i < 2) (hk : k' < 25)
    (pt : Signer.MenuMiss.Points o i k' t x z) : Signer.MenuMiss.Points o i k' y x z := by
  rcases a.before.outcome with ⟨o₁,disp,_⟩|⟨w,disp,_,_,joined⟩
  · have h2 := Signer.MenuMiss.Points.keep_away ho hi hk pt (disp.decision.outside · ·)
    exact Signer.MenuMiss.Points.keep_away ho hi hk h2 (a.next.outside · ·)
  · have h2 := Signer.MenuMiss.Points.keep_away ho hi hk pt (disp.decision.outside · ·)
    have h3 := joined.points ho hi hk h2
    exact Signer.MenuMiss.Points.keep_away ho hi hk h3 (a.next.outside · ·)

#print axioms AfterThird.returned_points
end Alias29.U2752.Signer.Scan.Attached.Route
