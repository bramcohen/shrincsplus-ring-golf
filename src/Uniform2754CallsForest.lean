import Uniform2754CallsBind
import Uniform2754CallsOwner
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match
open Alias29.Shortage (Ans)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 350000
set_option exponentiation.threshold 600
def parent (x : Ring) :=
 (if x.row = 0 then x.site.val else x.site.val/2)/2
theorem belongs {p o k} (h : bothRegion p o k) :
  ∃ x : Ring, x.p = p ∧ parent x = o.val ∧ x.packet = k.val := by
 rcases h with h|h
 all_goals
  obtain ⟨x,hp,i,e⟩ := half_loc h
  refine ⟨x,hp,?_,e⟩
  rw [parent,i]
  simp [sub] <;> omega
theorem owner_unique {p q o t k} (a : ownerRegion p o k) (b : ownerRegion q t k) :
  p = q ∧ o = t := by
 rcases a with a|⟨x,hx,ox,ex⟩ <;> rcases b with b|⟨y,hy,ty,ey⟩
 · obtain ⟨x,hx,ox,ex⟩ := belongs a
   obtain ⟨y,hy,ty,ey⟩ := belongs b
   have e := Ring.unique (ex.trans ey.symm)
   subst y
   exact ⟨hx.symm.trans hy, Fin.ext (ox.symm.trans ty)⟩
 · obtain ⟨x,_,_,ex⟩ := belongs a
   exact False.elim (separate x y (ex.trans ey.symm))
 · obtain ⟨y,_,_,ey⟩ := belongs b
   exact False.elim (separate y x (ey.trans ex.symm))
 · have e := Root.unique (ex.trans ey.symm)
   subst y
   exact ⟨hx.symm.trans hy,ox.symm.trans ty⟩
variable (w : Width) (p : Position)
theorem width_le : w.owners ≤ 64 := by cases w <;> decide
end
end Uniform2754.Calls.Wire
