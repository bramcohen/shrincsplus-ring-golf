import Uniform2752InteriorFoldLaw

/-! Isolate the initial helper positions from their independent
turn bits, ranks, terminal columns and remaining ticket bits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Law
variable (k : Fin 3) (q : ℕ)

abbrev Residual := Bits 44 × Vector11 × Column × Event.Other k

def ownerDraw : Bucket q ≃ (Fin q → Fin (Event.width k)) × (Fin q → Residual k) where
  toFun a := (fun i => (draw k (a i)).1.1,fun i => ((draw k (a i)).1.2,(draw k (a i)).2))
  invFun z i := (draw k).symm ((z.1 i,(z.2 i).1),(z.2 i).2)
  left_inv a := by funext i; simp
  right_inv z := by simp

theorem owner_draw (x : Fin q → Fin (Event.width k)) (z : Fin q → Residual k) (i : Fin q) :
    Event.owner k ((ownerDraw k q).symm (x,z) i) = x i := by
  have e := (ownerDraw k q).apply_symm_apply (x,z)
  exact congrFun (congrArg Prod.fst e) i

theorem avg_owners (f : Bucket q → ℚ) :
    avg f = avg (fun x => avg (fun z => f ((ownerDraw k q).symm (x,z)))) := by
  rw [avg_equiv (ownerDraw k q),avg_prod]

#print axioms owner_draw
#print axioms avg_owners
end InteriorFold.Law
end
end Short2755.Primary.RootGame.Alias29.Reentry
