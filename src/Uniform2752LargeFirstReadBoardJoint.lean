import Uniform2752LargeFirstReadBoardFirst
import Uniform2752LargeFirstReadBoardOrdinary
import Uniform2752LargeFirstReadJointCost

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

def pointOf {B : Finset (ℕ × ℕ)} (v : ↥B) : Interval := atPoint v.val.1 v.val.2

variable {q h : ℕ} {L N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → Shift) (r : Ticket) (M : Fin 11 → Miss) (c : Change)
    (labels : L → Fin 11 → Option (Fin q)) (x : p.History k t c)
    (fallback : Fin q) (date : N → ℕ) (near : L → N → Fin q) (b : ℕ)
    (T : ℕ → Terms) (D : Finset (Bundle P)) (U : Finset ℕ)

local notation "w" => Event.path k r
local notation "allPaid" => pool w U j T

def total (y : Bundle P) (n : ↥U → Refresh.Pick) :=
  bill x (marked (D := D) w j) (pointOf (B := allPaid)) (guardSource w δ) date r q b
    (earlier w j) (firstSites D y ∪ univ.biUnion (fun i => ordinary allPaid (pickSites w i.val (n i))))

theorem joint_lift (xs : List Arc) (a : Fin (P.len xs) → Marker) (hy : ⟨xs,a⟩ ∈ D)
    (hide : Contacts.Sieve.Small.Pick xs (List.ofFn a) → Prop)
    (e : routeDates w j M xs = U)
    (m : ↥(routeDates w j M xs) → Refresh.Pick) (hm : m ∈ plans w (routeDates w j M xs) j T) :
    jointCost P p k j t S δ r M c labels x xs m a fallback date near hide b ≤
      total P p k j t δ r c x date b T D U ⟨xs,a⟩ (e ▸ m) := by
  subst U
  have sub := covered hm
  have le := row_lift (p := p) (A := trialSites k j r M xs m) x
    (markerDate j (age xs (List.ofFn a))) (markerSource w j (age xs (List.ofFn a))
      (coordX xs (List.ofFn a))) (guardSource w δ)
    fallback labels date near hide b r S (includeMark hy) (includeSite sub)
    (marked w j) pointOf (earlier w j) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [sources,ordinary_union w _ m sub] at le
  unfold total
  rw [firstSites,dif_pos hy]
  exact le

#print axioms joint_lift
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
