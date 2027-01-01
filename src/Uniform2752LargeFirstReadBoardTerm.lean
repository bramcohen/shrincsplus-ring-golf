import Uniform2752LargeFirstReadBoardWeight

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

variable {q h : ℕ} {L N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → Shift) (r : Ticket) (M : Fin 11 → Miss) (c : Change)
    (labels : L → Fin 11 → Option (Fin q)) (x : p.History k t c)
    (fallback : Fin q) (date : N → ℕ) (near : L → N → Fin q) (b : ℕ)
    (K : Consts) (T : ℕ → Terms) (D : Finset (Bundle P)) (U : Finset ℕ) (β : ℚ)

local notation "w" => Event.path k r

theorem joint_term (pos : 0 ≤ β) (xs : List Arc) (a : Fin (P.len xs) → Marker)
    (hy : ⟨xs,a⟩ ∈ D) (hide : Contacts.Sieve.Small.Pick xs (List.ofFn a) → Prop)
    (e : routeDates w j M xs = U)
    (m : ↥(routeDates w j M xs) → Refresh.Pick) (hm : m ∈ plans w (routeDates w j M xs) j T) :
    let n : ↥U → Refresh.Pick := e ▸ m
    β * (pickCost (routeDates w j M xs) K T m * listFee (gaps xs.toFinset) (P.need xs) a *
      jointCost P p k j t S δ r M c labels x xs m a fallback date near hide b) ≤
      (firstWeight P k j w β ⟨xs,a⟩ * ∏ i, ordinaryWeight k w K T U i (n i)) *
        total P p k j t δ r c x date b T D U ⟨xs,a⟩ n := by
  subst U
  refine term_le P k j w β K T _ pos ⟨xs,a⟩ m _ _ ?_ ?_ ?_
  · exact bill_nn ..
  · exact joint_lift P p k j t S δ r M c labels x fallback date near b T D _
      xs a hy hide rfl m hm
  · exact support P p k j t S δ r M c labels x fallback date near b xs a hide m

#print axioms joint_term
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
