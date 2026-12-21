import Uniform2754ChainLateProofDpBankRows

/-! Count duplicate words before summing over target columns. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

theorem count_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ((range n).filter fun i => p i = true).card := by
  have eq : (List.range n).toFinset = range n := by ext; simp
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.nodup_range.filter p),
    List.toFinset_filter,eq]

namespace Bank
variable (n : ℕ) (key : ℕ → ℕ) (values : ℕ → ℕ → ℚ)

def ofKeys : Bank :=
  let words := (List.range n).map key
  ⟨words.dedup.map fun w => ((words.count w : ℚ) / n, values w)⟩

def keyIndex (z : ℕ) := ((List.range n).map key).dedup.idxOf (key z)

theorem counts_ofKeys (column : ℕ → ℕ → ℚ)
    (agree : ∀ z < n, ∀ m < 16, values (key z) m = column z m) :
    (ofKeys n key values).Counts n column (keyIndex n key) := by
  let words := (List.range n).map key
  let keys := words.dedup
  have seen (z : ℕ) (hz : z < n) : keyIndex n key z < keys.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr (List.mem_map.mpr
      ⟨z,List.mem_range.mpr hz,rfl⟩))
  refine ⟨fun z hz => by simpa [ofKeys] using seen z hz,?_,?_⟩
  · intro i hi
    have lt : i < keys.length := by simpa [ofKeys] using hi
    have eq : words.count keys[i] = ((range n).filter fun z => keyIndex n key z = i).card := by
      unfold words
      rw [List.count_eq_countP,List.countP_map,count_range]
      apply congrArg Finset.card
      apply filter_congr
      intro z hz
      have e : keys[keyIndex n key z]'(seen z (mem_range.mp hz)) = key z :=
        List.getElem_idxOf (seen z (mem_range.mp hz))
      change (key z == keys[i]) = true ↔ _
      rw [beq_iff_eq,←e]
      exact (List.nodup_dedup words).getElem_inj_iff
    rw [Bank.weight,ofKeys,List.getElem?_map,List.getElem?_eq_getElem lt]
    exact congrArg (fun l : ℕ => (l : ℚ) / n) eq
  · intro z hz m hm
    rw [Bank.below,ofKeys,List.getElem?_map,List.getElem?_eq_getElem (seen z hz)]
    change values (keys[keyIndex n key z]'(seen z hz)) m = _
    rw [show keys[keyIndex n key z]'(seen z hz) = key z from List.getElem_idxOf (seen z hz)]
    exact agree z hz m hm

#print axioms counts_ofKeys
end Bank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
