import HeavyGrouped2752
import Uniform2754ChainLateProofCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

namespace JointPrice
variable {n j : ℕ} (k : Fin 3) (hn : 0 < n) (hj : j < 44)

abbrev Key := ℕ × Profile

def cells (n : ℕ) :=
  ((range (n+1)) ×ˢ grid n).filter fun z =>
    z.1 ≤ z.2.recent ∧ z.2.high + z.2.mid ≤ z.2.recent

def key (x : Ticket) (H : Region n) : Key :=
  ((representative k hn hj x H).C.card,regionLabel k hn hj x H)

theorem inside (x : Ticket) (H : Region n) : key k hn hj x H ∈ cells n := by
  let v := representative k hn hj x H
  change (v.C.card,(exactSnapshot v).profile) ∈ cells n
  have sz : v.C.card ≤ n := by simpa using card_le_univ v.C
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),inGrid v⟩,?_,?_⟩
  · change v.C.card ≤ (exactSnapshot v).profile.recent
    rw [← young_card]
    exact card_le_card (fun _ h => mem_union_left _ h)
  · simp only [Snapshot.profile,packed]
    omega

def part (x : Ticket) (z : Key) :=
  ∑ H ∈ (regions k hn hj x).filter (fun H => key k hn hj x H = z),regionWeight k hn hj x H

def mass (z : Key) := avg fun x => part k hn hj x z

theorem mass_nn (z : Key) : 0 ≤ mass k hn hj z := by
  unfold mass avg part
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun H _ => ?_) (by positivity)
  unfold regionWeight
  dsimp only
  apply mul_nonneg (probNN _)
  exact prod_nonneg fun i _ => zero_le_one.trans (Reserve.one _ i)

theorem collect (F : Ticket → Region n → ℚ) (K : Key → ℚ)
    (bound : ∀ x, ∀ H ∈ regions k hn hj x,
      F x H ≤ regionWeight k hn hj x H * K (key k hn hj x H)) :
    avg (fun x => ∑ H ∈ regions k hn hj x, F x H) ≤
      ∑ z ∈ cells n, mass k hn hj z * K z := by
  have step (x : Ticket) : (∑ H ∈ regions k hn hj x, F x H) ≤
      ∑ z ∈ cells n, K z * part k hn hj x z := by
    rw [← sum_fiberwise_of_maps_to (fun H _ => inside k hn hj x H) (F x)]
    refine sum_le_sum fun z _ => ?_
    rw [part,mul_sum]
    refine sum_le_sum fun H h => ?_
    obtain ⟨mem,eq⟩ := mem_filter.mp h
    exact (bound x H mem).trans_eq (by rw [eq,mul_comm])
  refine (avgMono step).trans_eq ?_
  rw [LateCount.meanSum]
  refine sum_congr rfl fun z _ => ?_
  rw [avgTimes,mul_comm,mass]

#print axioms inside
#print axioms mass_nn
#print axioms collect
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
