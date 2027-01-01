import HeavyReadMask2752

namespace Uniform2752.Heavy.Middle.Read
open Finset
set_option autoImplicit false
noncomputable section

def completions (a : Fin 5) (b w : Word) : Finset Word :=
  Fintype.piFinset fun i => if i ∈ reads a b w then {w i} else univ

theorem compatible (a : Fin 5) (b w v : Word) :
    v ∈ completions a b w ↔ agrees a b w v := by
  rw [completions,Fintype.mem_piFinset]
  constructor
  · intro h i hi
    exact (mem_singleton.mp (by simpa only [if_pos hi] using h i : v i ∈ ({w i} : Finset Bool))).symm
  · intro h i
    split
    · next hi => exact mem_singleton.mpr (h i hi).symm
    · exact mem_univ _

theorem read_length (a : Fin 5) (b w : Word) :
    (reads a b w).card = min 4 (stop a b w + 1) - a.val := by
  have e : (reads a b w).image Fin.val = Ico a.val (min 4 (stop a b w+1)) := by
    ext x
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨_,h⟩ := mem_filter.mp hi
      omega
    · intro h
      exact ⟨⟨x,by omega⟩,mem_filter.mpr ⟨mem_univ _,h.1,by dsimp; omega⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,Nat.card_Ico]

theorem completion_count (a : Fin 5) (b w : Word) :
    (completions a b w).card = 2^(4-(reads a b w).card) := by
  rw [completions,Fintype.card_piFinset]
  let R := reads a b w
  have e (i : Fin 4) : (if i ∈ R then ({w i} : Finset Bool) else univ).card =
      if i ∈ Rᶜ then 2 else 1 := by
    by_cases h : i ∈ R <;> simp [h]
  change (∏ i, (if i ∈ R then ({w i} : Finset Bool) else univ).card) = 2^(4-R.card)
  simp_rw [e]
  rw [prod_ite_mem,univ_inter,prod_const,card_compl,Fintype.card_fin]

def paddingWeight (a : Fin 5) (b w : Word) : ℚ := 2^(reads a b w).card / 16

theorem completion_unit (a : Fin 5) (b w : Word) :
    (completions a b w).card * paddingWeight a b w = 1 := by
  have h : (reads a b w).card ≤ 4 := by simpa using card_le_univ (reads a b w)
  rw [completion_count,paddingWeight,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    ← pow_add,Nat.sub_add_cancel h]
  norm_num

#print axioms compatible
#print axioms read_length
#print axioms completion_count
#print axioms completion_unit
end
end Uniform2752.Heavy.Middle.Read
