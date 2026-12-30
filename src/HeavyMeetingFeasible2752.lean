import HeavyMeetingOrder2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
variable (f : Option (Fin 4)) (F : Finset (Fin q))
variable (h : Forced k a r z f F)
  (u : Fin (number k a r z.val) ≃ ↥(initial k a r z))
  (v : Fin (arrived k a r z - compulsory f) ≃ ↥(incoming k a r z \ F))
  (w : Fin (compulsory f) ≃ ↥F)

theorem completed_mem (t : WordTariff.Data)
    (p : Positions (number k a r z.val) (arrived k a r z) f → Read.Word)
    (ok : ∀ j, let x := draw k a r z (ordering k a r z f F u v w h j)
               agrees x.1 (bits (Event.turn r) (4*z.val)) x.2.2 (p j)) :
    let b := bits (Event.turn r) (4*z.val)
    let s := starts (WordTariff.inputs t k z) (number k a r z.val) (arrived k a r z) f
    let x := draw k a r z ∘ ordering k a r z f F u v w h
    (fun j => ((x j).1,(x j).2.1,p j)) ∈
      (feasible (R:=Fin (radix z.val)) s b (number k a r (z.val+1))).filter
        fun y => common (strict z) (blockRank z r) b y = actual k a r z := by
  have joint := physical_padded k a r z (ordering k a r z f F u v w h) p ok
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,joint.2⟩,joint.1⟩
  exact Fintype.mem_piFinset.mpr fun j => mem_product.mpr
    ⟨start_ok k a r z f F h u v w t j,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩

#print axioms completed_mem
end Meeting
end
end Uniform2752.Heavy.Middle
