import Uniform2754CarrierGridRead

/-! Number rank subsets by the four low bits. A concrete subset sum
can use a bitwise test and a fixed length list. -/
namespace Uniform2754.CarrierGrid
open Finset
set_option maxHeartbeats 1800000

def decode (s : Fin 16) : Column := univ.filter fun i => s.val.testBit i.val

theorem mem_decode (s : Fin 16) (i : Fin 4) : i ∈ decode s ↔ s.val.testBit i.val := by
  simp [decode]

theorem injective_decode : Function.Injective decode := by
  have eq : ∀ s t : Fin 16, (∀ i : Fin 4, s.val.testBit i.val = t.val.testBit i.val) → s=t := by
    decide +kernel
  intro s t h
  apply eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [← mem_decode,← mem_decode,h]

noncomputable def number : Fin 16 ≃ Column :=
  Equiv.ofBijective decode ((Fintype.bijective_iff_injective_and_card decode).mpr
    ⟨injective_decode,by simp [Column,Fintype.card_finset]⟩)

theorem subset_decode (s t : Fin 16) :
    decode s ⊆ decode t ↔ s.val &&& t.val = s.val := by
  have lemma4 : ∀ a b : Fin 16,
      (∀ i : Fin 4, a.val.testBit i.val → b.val.testBit i.val) ↔ a.val &&& b.val = a.val := by
    decide +kernel
  simp only [← lemma4, Finset.subset_iff, mem_decode]

theorem superSum_eq (v : ℕ → ℕ) (s : Fin 16) :
    superSum v s.val = total (fun M => v (number.symm M).val) (decode s) := by
  unfold superSum total
  rw [← Equiv.sum_comp number]
  simp only [Equiv.symm_apply_apply]
  change _ = ∑ i : Fin 16, if decode s ⊆ decode i then v i.val else 0
  simp only [subset_decode]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]

#print axioms superSum_eq
end Uniform2754.CarrierGrid
