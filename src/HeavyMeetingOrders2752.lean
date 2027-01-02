import HeavyMeetingPrice2752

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

abbrev Ordinary := Fin (arrived k a r z - compulsory f)

def namesAt (p : Equiv.Perm (Ordinary k a r z f)) (i : Ordinary k a r z f) :=
  (v (p i)).val

theorem names_inj : Function.Injective (namesAt k a r z f F v) := by
  intro p s eq
  exact Equiv.ext fun i => v.injective (Subtype.ext (congrFun eq i))

theorem names_eq (p : Equiv.Perm (Ordinary k a r z f)) (i : Ordinary k a r z f) :
    (ordering k a r z f F u (p.trans v) w h (.inr (.inl i))).val =
    namesAt k a r z f F v p i := rfl

theorem orders_mass (t : WordTariff.Data) (P : Words.Mask → ℚ) :
    (∑ p : Equiv.Perm (Ordinary k a r z f),
      (∑ y ∈ (accepted k a r z f t).filter
          (tracks (targetBits r z) (observed k a r z f F u (p.trans v) w h)),
        share (targetBits r z) y * P (common (strict z) (blockRank z r) (targetBits r z) y)) /
      ((arrived k a r z - compulsory f).factorial : ℚ)) = P (actual k a r z) := by
  apply order_average
  intro p
  exact tracked_mass k a r z f F h u (p.trans v) w t P

#print axioms names_inj
#print axioms names_eq
#print axioms orders_mass
end Meeting
end
end Uniform2752.Heavy.Middle
