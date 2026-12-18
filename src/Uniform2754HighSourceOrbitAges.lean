import Uniform2754HighSourceOrbitExposure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t d : ℕ} {r : Site}
    (P : Prefix s f k t)

theorem nonzero {F : Ticket → Prop} {x : Ticket} (h : pin k t d r F x) (j : ℕ) :
    0 < unitRate k t d r j F := by
  unfold unitRate
  rw [if_pos (show ∃ y,pin k t d r F y from ⟨x,h⟩)]
  positivity

theorem earliest (role : Role P d r) (z : Seat) (x : Ticket)
    (hit : pin k t d r (prep P z) x) : 9 ≤ d ∧ (z=.A ∨ 10 ≤ d) := by
  have w := (single P role).2
  unfold allowed at w
  by_cases a : d<9
  · rw [if_pos a] at w
    simp only [Prefix.weights,Prod.mk.injEq] at w
    cases z <;> simp only [prep,atSeat] at hit
    case A => exact False.elim ((nonzero hit s.a).ne w.1.symm)
    case B => exact False.elim ((nonzero hit 1).ne w.2.1.symm)
    case C => exact False.elim ((nonzero hit (s.b+1)).ne w.2.2.symm)
  refine ⟨by omega,?_⟩
  by_cases b : d=9
  · rw [if_neg a,if_pos b] at w
    simp only [Prefix.weights,Prod.mk_le_mk] at w
    cases z <;> simp only [prep,atSeat] at hit
    case A => exact Or.inl rfl
    case B => exact False.elim ((not_le_of_gt (nonzero hit 1)) w.2.1)
    case C => exact False.elim ((not_le_of_gt (nonzero hit (s.b+1))) w.2.2)
  exact Or.inr (by omega)

theorem noInitial (role : Role P d r) (z : Seat) (x : Ticket)
    (hit : pin k t d r (prep P z) x) (lag : ℕ) (h : lag ≤ 3) : lag+4 < d := by
  have a := (earliest P role z x hit).1
  omega
#print axioms earliest
#print axioms noInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
