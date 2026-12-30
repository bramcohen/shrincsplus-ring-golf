import Uniform2752LargeFirstReadBoardJoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {L N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → Shift) (r : Ticket) (M : Fin 11 → Miss) (c : Change)
    (labels : L → Fin 11 → Option (Fin q)) (x : p.History k t c)
    (fallback : Fin q) (date : N → ℕ) (near : L → N → Fin q) (b : ℕ)

def firstLive (w : Path) (y : Bundle P) :=
  Fintype.card (Positions y) ≤ q ∧ ∀ z, 7-k.val ≤ (atMarker w j y z).start

def paidLive (w : Path) (s : ℕ) (m : Refresh.Pick) :=
  ∀ v ∈ pickSites w s m, 7-k.val ≤ v.1

local notation "w" => Event.path k r

theorem support (xs : List Arc) (a : Fin (P.len xs) → Marker)
    (hide : Contacts.Sieve.Small.Pick xs (List.ofFn a) → Prop)
    (m : ↥(routeDates w j M xs) → Refresh.Pick)
    (live : jointCost P p k j t S δ r M c labels x xs m a fallback date near hide b ≠ 0) :
    firstLive P k j w ⟨xs,a⟩ ∧ ∀ s : ↥(routeDates w j M xs), paidLive k w s.val (m s) := by
  unfold jointCost rowCost at live
  split at live
  · rename_i ok
    refine ⟨⟨ok.2,fun z => ok.1.1 (.inl z)⟩,?_⟩
    intro s v hv
    have hit : v ∈ trialSites k j r M xs m :=
      mem_biUnion.mpr ⟨s,mem_univ _,hv⟩
    exact ok.1.1 (.inr (.inl ⟨v,hit⟩))
  exact (live rfl).elim

#print axioms support
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
