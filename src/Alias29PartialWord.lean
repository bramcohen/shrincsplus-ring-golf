import Alias29ContactsPairTicket
import Alias29CoverSecondary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H]
def partialNeed (b : Fin 11) (d : Fin 4) (incoming : Bool) (w : Path) (a : H → Path) (r : Ranks H) :=
  (incoming=true → 0<4*b.val ∧ supply w a (4*b.val)) ∧
  (∀ t, 4*b.val ≤ t → t < 4*b.val+d.val → covered w a r t ∨ supply w a (t+1)) ∧
  ¬covered w a r (4*b.val+d.val)
def due (incoming : Bool) (d : Fin 4) (mask : Mask) :=
  needMask incoming (mask.filter fun i => i.val < d.val)
theorem choose (b : Fin 11) (d : Fin 4) (incoming : Bool) (w : Path) (a : H → Path)
    (z : Row H b) (r : Ranks H) (h : partialNeed b d incoming w a (put b z r)) :
    ∃ m : Mask, d∈m ∧ Duties w (4*b.val) (due incoming d m) a ∧
      digitMask a w b.val m z.1 z.2 := by
  let q := put b z r
  let m := univ.filter (fun j : Fin 4 => ¬covered w a q (4*b.val+j.val))
  have e (j : Fin 4) : j∈m ↔ ¬covered w a q (4*b.val+j.val) := by simp [m]
  refine ⟨m,(e _).mpr h.2.2,?_,?_⟩
  · intro j hj
    have v := (mem_filter.mp hj).2
    split at v
    · rename_i eq;rw [eq,Nat.add_zero];exact h.1 v
    · rename_i ne
      obtain ⟨l,u⟩ := mem_filter.mp v
      change j.val-1 < d.val at u
      have y := h.2.1 (4*b.val+(j.val-1)) (by omega) (by omega)
      have t := y.resolve_left ((e _).mp l)
      rw [show 4*b.val+(j.val-1)+1=4*b.val+j.val by omega] at t
      exact ⟨by omega,t⟩
  have y : ∀ j : Fin 4, covered w a q (4*b.val+j.val) ↔ j∉m := by
    intro j;rw [e];simp
  have t := (stripMask a w m b q.1 q.2).mp y
  simpa only [q,put,Function.update_self] using t
theorem cutoff (incoming : Bool) (d : Fin 4) (m : Mask) (j : Fin 4) (h : j∈due incoming d m) :
    j.val ≤ d.val := by
  have v := (mem_filter.mp h).2
  split at v
  · omega
  have u := (mem_filter.mp v).2
  change j.val-1 < d.val at u
  omega
#print axioms choose
#print axioms cutoff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
