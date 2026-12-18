import Uniform2754ChainWarmProofTraceStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

def fromYoung (u q k p d scale : ℕ) (I Y : Finset Marked) (w R : Marked → ℕ) :
    SumAt Slot := fun f =>
  ∑ y ∈ Y,
    let r := q-y.base.size
    let a := denom u (index p)
    let hits := I.filter (fun x => young x = y)
    let data := ageTotal (R y) a (numer u (index p)) q hits w
    dualScan y.base.two y.two fun i h =>
      rounded (R y) (r+1) data (d*a^r) scale fun m =>
        if i+m<k then f (.inl (compress y (i+m) i h)) else 0

theorem startGroups {u q d scale : ℕ} (k p : ℕ) (I Y : Finset Marked) (w R : Marked → ℕ)
    (hu : Width u) (hq : q ≤ 28) (hd : 0 < d) (hi : 0 < scale) (hs : ∀ s ∈ I,Sound s q)
    (groups : ∀ s ∈ I, young s ∈ Y)
    (fit : ∀ y ∈ Y, ageTotal 1 (denom u (index p)) (numer u (index p)) q
      (I.filter (fun x => young x = y)) w < R y) :
    Dominates (arrive u k q p (rowMass I w d)) (fromYoung u q k p d scale I Y w R) := by
  intro f nn
  unfold fromYoung arrive rowMass
  rw [←sum_fiberwise_of_maps_to groups]
  apply sum_le_sum
  intro y hy
  exact ageRounded p k d scale y hd hi (fit y hy) hu hq
    (fun s h => hs _ (mem_filter.mp h).1) (fun s h => (mem_filter.mp h).2)
    f (fun _ => nn _)

def fromBuckets (P : Shelf) (unit u p d scale : ℕ) (K : PolicyRow)
    (I Y : Finset Key) (w R : Key → ℕ) : SumAt Row := fun f =>
  ∑ b ∈ Y,
    let hits := I.filter (fun x => bucket x = b)
    let data := fun z => batch (R b) (b.live+1) hits w (keyPrice P unit u p z)
    rounded (R b) (b.live+1) (data false) (d*unit) scale
      (fun j => f (chooseRow K p (b.next j 0))) +
    rounded (R b) (b.live+1) (data true) (d*unit) scale
      (fun j => f (chooseRow K p (b.next j 1)))

theorem rankGroups {unit d scale : ℕ} (P : Shelf) (u p k q : ℕ) (K : PolicyRow)
    (I Y : Finset Key) (w R : Key → ℕ) (hd : 0 < d) (hi : 0 < scale) (hp : 0 < unit)
    (groups : ∀ s ∈ I, bucket s ∈ Y)
    (fit : ∀ b ∈ Y, ∀ z,batch 1 (b.live+1) (I.filter (fun x => bucket x = b))
      w (keyPrice P unit u p z) < R b) :
    Dominates (rank k q (lanes P unit u) K p (keyMass I w d))
      (fromBuckets P unit u p d scale K I Y w R) := by
  intro f nn
  unfold fromBuckets rank keyMass
  rw [←sum_fiberwise_of_maps_to groups]
  apply sum_le_sum
  intro b hb
  refine le_trans (rankBatch P unit u p k q K _ w d b
    (fun x h => (mem_filter.mp h).2) (fit b hb) f).le ?_
  exact add_le_add
    (priceRound _ _ _ (by positivity) hi _ (fun j _ => nn _)).1
    (priceRound _ _ _ (by positivity) hi _ (fun j _ => nn _)).1

#print axioms startGroups
#print axioms rankGroups

theorem Dominates.trans {α : Type} {x y z : SumAt α}
    (a : Dominates x y) (b : Dominates y z) : Dominates x z :=
  fun g nn => (a g nn).trans (b g nn)

theorem mixed {u q d scale unit : ℕ} (P : Shelf) (k p : ℕ) (K : PolicyRow)
    (I Y : Finset Marked) (w R : Marked → ℕ) (J B : Finset Key) (v W : Key → ℕ)
    (hu : Width u) (hq : q ≤ 28) (hd : 0 < d) (hi : 0 < scale)
    (hp : 0 < unit) (hs : ∀ s ∈ I,Sound s q)
    (groups : ∀ s ∈ I, young s ∈ Y)
    (fit : ∀ y ∈ Y, ageTotal 1 (denom u (index p)) (numer u (index p)) q
      (I.filter (fun x => young x = y)) w < R y)
    (buckets : ∀ x ∈ J, bucket x ∈ B)
    (capacity : ∀ b ∈ B, ∀ z,batch 1 (b.live+1) (J.filter (fun x => bucket x = b))
      v (keyPrice P unit u p z) < W b)
    (H : Finset Marked) (a : Marked → ℕ) (z : ℕ → ℕ) (good : ∀ s ∈ H,Sound s q)
    (age : Dominates (fromYoung u q k p d scale I Y w R) (keyMass J v scale))
    (after : Dominates (fromBuckets P unit u p scale scale K J B v W)
      (rowMass H a scale + wild q scale z))
    (M : ℕ → ℕ → ℕ → ℕ) (old : ℕ → ℕ)
    (rates : ∀ l ≤ q, ∀ n ≤ q-l, n < k → ∀ j ≤ l+n, ∀ t ≤ n,
      both P unit u p l n t j ≤ M l n j) :
    Below q (push u k q (lanes P unit u) K p (rowMass I w d + wild q scale old))
      (rowMass H a scale + wild q scale (fun j => z j + up (projected q k M old j) unit 1)) := by
  have eq : wild q scale (fun j => z j + up (projected q k M old j) unit 1) =
      wild q scale z + wild q scale (fun j => up (projected q k M old j) unit 1) := by
    funext f
    simp only [wild, Pi.add_apply,Nat.cast_add,add_div,add_mul,sum_add_distrib]
  rw [eq,←add_assoc]
  apply parallel
  · exact completed P unit u p k q K I w d J v scale _ (guardMixed _ _ _ good)
      ((startGroups k p I Y w R hu hq hd hi hs groups fit).trans age)
      ((rankGroups P u p k q K J B v W hi hi hp buckets capacity).trans after)
  exact wildStep hp hi u k q p _ K M old
    (fun l hl n hn hk j hj => majorBound _ _ _ _ _ _ _ _ (rates l hl n hn hk j hj))

#print axioms mixed
