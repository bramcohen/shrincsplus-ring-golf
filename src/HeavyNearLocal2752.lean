import HeavyNearRead2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (v : Data) (z : Fin 11) (l : Entry) (f : Option (Fin 4))
  (b : Read.Word) (x : Sample z l f) (u : Lane l f)

theorem ordinary_prior (ok : x.2 ∈ pool v k z l f b)
    (e : ordinary (f:=f) u = true) :
    (x.2 u).1 = enter (prior (x.2 u).1) := by
  have h := (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp ok).1 u)).1
  rcases u with i|(i|i)
  · simp [ordinary] at e
  · obtain ⟨j,_,hj⟩ := mem_image.mp h
    rw [← hj]
    apply congrArg enter
    exact Fin.ext (by simp [prior,enter,Nat.mod_eq_of_lt j.isLt])
  simp [ordinary] at e

variable (a : Bucket q) (r : Ticket) (i : Fin q)

theorem classify (ok : x.2 ∈ pool v k z l f b) (h : Observed k a r z i b (x.2 u))
    (j : Fin 4) (hj : j ∈ localBits z l f b x u) :
    ((Event.path k (a i)).site (4*z.val+j.val) = (Event.path k r).site (4*z.val+j.val) ∧
      Event.turn (a i) (4*z.val+j.val) = (x.2 u).2.2 j) ∨
    (ordinary (f:=f) u = true ∧ a i ∈ arrival k r (4*z.val+j.val) ∧
      Event.turn (a i) (4*z.val+j.val) = !(b j)) := by
  unfold localBits requested at hj
  dsimp only at hj
  split at hj
  · rename_i e
    rcases mem_insert.mp hj with rfl | mem
    · exact .inr ⟨e,entry_bit k a r z i b _ h _ (ordinary_prior k v z l f b x u ok e)⟩
    exact .inl (central k a r z i b _ h j mem)
  exact .inl (central k a r z i b _ h j hj)

end Target.Owners

#print axioms Target.Owners.ordinary_prior
#print axioms Target.Owners.classify
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
