import RetainLastProjection2752
import Uniform2754ChainRimBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
namespace LastBucket2752
open _root_.Uniform2754.ChainRimPack
open _root_.Uniform2754.ChainRimPack.LastProjection2752 (project)
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

def projectedWord (a : Bucket) (s l y : ℕ) :=
  (List.range a.size).foldl (fun z i =>
    z + extractBin a.freq i * LastProjection2752.slice (asLines a.rows i) s l y) 0

private theorem grouped {M N : ℕ} (idx : Fin M → Fin N)
    (rows : Fin M → LineTriple) (lines : Fin N → LineTriple)
    (same : ∀ i, rows i = lines (idx i)) (freq : Fin N → ℕ)
    (ok : ∀ j, freq j = (univ.filter (fun i => idx i = j)).card)
    (f : LineTriple → ℕ) :
    (∑ i, f (rows i)) = ∑ j, freq j * f (lines j) := by
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ (univ : Finset (Fin M)),
    idx i ∈ (univ : Finset (Fin N)) from fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [ok]
  have z : ∀ j ∈ (univ.filter (fun a => idx a=i)), f (rows j) = f (lines i) := by
    intro j hj
    rw [same,(mem_filter.mp hj).2]
  rw [sum_congr rfl z,sum_const,nsmul_eq_mul,Nat.cast_id]

private theorem read_eq {a : Bucket} {u : ℕ} {b : Fin 11} {x : Fin 16}
    (ok : a.Good u b 1 x) (s l y : ℕ) :
    projectedWord a s l y =
      ∑ i, LastProjection2752.slice ((profiles u b 1 (maskFlags x) (Or.inr rfl)).data i) s l y := by
  have h (i : Fin (radix b.val)) :
      extractBin a.bins i.val < a.size ∧ matchRow (quickProfile u b.val 1 (testRank b.val i (maskFlags x)))
        (asLines a.rows (extractBin a.bins i.val)) = true := by
    have z := List.all_eq_true.mp ok.1 i (List.mem_finRange _)
    simpa [catalogueCheck] using z
  let idx : Fin (radix b.val) → Fin a.size := fun i => ⟨_,(h i).1⟩
  unfold projectedWord
  rw [rangeFold, ← ok.2]
  symm
  exact grouped idx (profiles u b 1 (maskFlags x) (Or.inr rfl)).data
    (fun i => asLines a.rows i.val)
    (fun i => (quick_eq u b 1 (maskFlags x) (Or.inr rfl) i).symm.trans (sameRow _ _ (h i).2))
    (fun i => extractBin (spectrum a.bins (radix b.val)) i.val)
    (frequency _ _ _ _ (fun _ => rfl) (by unfold radix; split_ifs <;> decide))
    (fun r => LastProjection2752.slice r s l y)

theorem digit {a : Bucket} {u : ℕ} {b : Fin 11} {x : Fin 16}
    (ok : a.Good u b 1 x) {q j s l y : ℕ}
    (hq : q ≤ 28) (h : s+l+y=q) (hj : j ≤ q) :
    wordLimb (a.read false q) (j+cell q l y) =
      wordLimb (projectedWord a s l y) j * (q.choose y * (q-y).choose l) := by
  rw [a.limb ok (Or.inr rfl) hq h hj false (by simp), read_eq ok, wordEq, wordEq]
  have pop : (∑ _ : Fin (radix b.val), (1:ℕ)) ≤ 2025 := by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    unfold radix
    split_ifs <;> decide
  let P := profiles u b 1 (maskFlags x) (Or.inr rfl)
  exact LastProjection2752.project P.data P.cap pop hq h hj

end
end LastBucket2752
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
