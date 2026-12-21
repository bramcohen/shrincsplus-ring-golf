import Uniform2754ChainLateProofDpBankWords

/-! A generated column tests only the four low bits, just as unpack does.
This gives equality on arbitrary input lists, even outside the scheduled histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset CensusDp

theorem wordBank_below (b z : ℕ) (hz : z < Paths.radix b) (m : ℕ) :
    (wordBank b).below (Bank.keyIndex (Paths.radix b) (alphabetKey b) z) m =
      fractionAt b z (unpack m) := by
  let words := (List.range (Paths.radix b)).map (alphabetKey b)
  have seen : words.dedup.idxOf (alphabetKey b z) < words.dedup.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr (List.mem_map.mpr
      ⟨z,List.mem_range.mpr hz,rfl⟩))
  rw [Bank.below,wordBank,Bank.ofKeys,Bank.keyIndex,List.getElem?_map,
    List.getElem?_eq_getElem seen]
  change columnFraction words (words.dedup[words.dedup.idxOf (alphabetKey b z)]'seen) m = _
  rw [List.getElem_idxOf seen]
  exact columnFraction_eq b z hz m

theorem wordBank_price (b : ℕ) (masks : List ℕ) (fail : ℕ) :
    bankPrice (wordBank b) masks fail =
      blockPrice (fun z m => fractionAt b z (unpack m)) (rankWeight b)
        (List.range (Paths.radix b)) masks fail := by
  unfold bankPrice blockPrice rawPrice
  refine congrArg (max 0) (congrArg List.sum (List.map_congr_left ?_))
  intro a _
  refine congrArg (((-1 : ℚ) ^ (unpack a).card) * ·) ((wordBank_counts b).average _ _ ?_)
  intro z hz
  refine congrArg List.prod (List.map_congr_left ?_)
  intro m _
  exact wordBank_below b z hz _

theorem wordBank_zero (b : ℕ) (masks : List ℕ) (fail : ℕ) :
    bankPrice (wordBank b) (0 :: masks) fail = bankPrice (wordBank b) masks fail := by
  rw [wordBank_price,wordBank_price]
  apply blockPrice_zero
  intro z
  have empty : unpack 0 = ∅ := by ext; simp
  rw [empty,fraction_empty]

#print axioms wordBank_price
#print axioms wordBank_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
