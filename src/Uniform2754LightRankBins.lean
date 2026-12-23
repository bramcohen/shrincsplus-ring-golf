import Uniform2754LightRankSlice
import Uniform2754ChainRimBook

/-! UNTESTED. Use only the distinct lines of a checked bucket.
The one-dimensional word supplies all j at a fixed split. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Uniform2754.ChainRimPack
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
namespace RankSlice

def packed (p : Bucket) (k l t : ℕ) :=
  (List.range p.size).foldl (fun a i =>
    a + extractBin p.freq i * product k l t (asLines p.rows i)) 0

theorem packed_eq (p : Bucket) {u : ℕ} {b : Fin 11} {n : ℕ} {x : Fin 16}
    (ok : p.Good u b n x) (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1) (k l t : ℕ) :
    packed p k l t = ∑ i, product k l t ((profiles u b n (maskFlags x) hn).data i) := by
  have h (i : Fin (radix b.val)) :
      extractBin p.bins i.val < p.size ∧
        matchRow (quickProfile u b.val n (testRank b.val i (maskFlags x)))
          (asLines p.rows (extractBin p.bins i.val)) = true := by
    have z := List.all_eq_true.mp ok.1 i (List.mem_finRange _)
    simpa [catalogueCheck] using z
  let f : Fin (radix b.val) → Fin p.size := fun i => ⟨_,(h i).1⟩
  have same (i : Fin (radix b.val)) :
      (profiles u b n (maskFlags x) hn).data i = asLines p.rows (f i).val :=
    (quick_eq u b n (maskFlags x) hn i).symm.trans (sameRow _ _ (h i).2)
  unfold packed
  rw [rangeFold, ← ok.2]
  symm
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ (univ : Finset (Fin (radix b.val))),
    f i ∈ (univ : Finset (Fin p.size)) from fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [frequency p.bins _ _ f (fun _ => rfl) (by unfold radix; split_ifs <;> decide)]
  suffices z : ∀ j ∈ (univ.filter (fun a => f a=i)),
      product k l t ((profiles u b n (maskFlags x) hn).data j) =
        product k l t (asLines p.rows i.val) by
    rw [sum_congr rfl z, sum_const, nsmul_eq_mul, Nat.cast_id]
  intro j hj
  rw [same, (mem_filter.mp hj).2]

theorem limb (p : Bucket) {u : ℕ} {b : Fin 11} {n : ℕ} {x : Fin 16}
    (ok : p.Good u b n x) (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1)
    {q j k l t : ℕ} (hq : q ≤ 28) (h : k+l+t=q) (hj : j ≤ q) :
    wordLimb (packed p k l t) j * (q.choose t * (q-t).choose l) =
      wordLimb (p.read false q) (j+cell q l t) := by
  rw [packed_eq p ok hn, p.limb ok hn hq h hj false (by simp)]
  apply extract _ (profiles u b n (maskFlags x) hn).cap _ hq h hj
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  unfold radix
  split_ifs <;> decide

#print axioms limb
end RankSlice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
