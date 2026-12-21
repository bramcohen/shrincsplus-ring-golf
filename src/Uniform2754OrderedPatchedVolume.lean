import Uniform2754OrderedPatchedLane
import Uniform2754OrderedNearRows
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional


open Partial.Ordered
open _root_.Uniform2754.OrderedAssign.Placement

theorem laneVolume (f : Fin g.length ↪ Fin n)
    (packet : LivePacket k A (routeOf k z) j M st date inner)
    (pre : Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x))
    (hi : j+1 ≤ 32) (short : m.val < 8)
    (hg : g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3))
    (lag : ℕ) (plan : Plan g.length) (pin : Fin g.length → Pin)
    (U : Fin n → Finset Ticket) (sub : ∀ a, U a ⊆ tickets (pinSets j z A g f) a)
    (hits : ∀ i, ∀ a ∈ U (f i), firstVisit (Event.path k a) (Event.path k x) j lag g i (plan i) (pin i)) :
    ((Fintype.piFinset U).card : ℚ) ≤
      ((Fintype.piFinset (tickets (pinSets j z A g f))).card : ℚ) *
      ∏ i, laneWeights lag g.length i.val (g.get i).1 (plan i) := by
  let R := fun a => (U a).card
  let T := fun a => (tickets (pinSets j z A g f) a).card
  let W := fun i : Fin g.length => laneWeights lag g.length i.val (g.get i).1 (plan i)
  let V := univ.image f
  obtain ⟨_,legal⟩ := Cover.route_bounds (min_le_left _ _) (List.mem_toFinset.mp hg)
  have h : (∏ a ∈ V, (R a:ℚ)) ≤ (∏ a ∈ V, (T a:ℚ)) * ∏ i, W i := by
    unfold V
    rw [prod_image f.injective.injOn,prod_image f.injective.injOn,←prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
    have := (legal _ (List.get_mem g i)).1
    exact ownerRate f i packet pre hi (by omega) hg lag (plan i) (pin i)
      (U (f i)) (sub _) (hits i)
  have r : (∏ a ∈ Vᶜ, (R a:ℚ)) ≤ ∏ a ∈ Vᶜ, (T a:ℚ) :=
    prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun a _ => Nat.cast_le.mpr (card_le_card (sub a)))
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod]
  change (∏ a, (R a:ℚ)) ≤ (∏ a, (T a:ℚ)) * ∏ i, W i
  rw [←prod_mul_prod_compl V (fun a => (R a:ℚ)),←prod_mul_prod_compl V (fun a => (T a:ℚ)),mul_right_comm]
  exact mul_le_mul h r (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    ((prod_nonneg fun _ _ => Nat.cast_nonneg _).trans h)
#print axioms laneVolume
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
