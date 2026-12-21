import Uniform2754ChainLateProofDpPriceBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Finset CensusDp
noncomputable section
variable {n j t : ℕ} {b : Fin 11} {A : ℕ → Finset (Fin n)}

theorem four_bits {x : ℕ} (h : ∀ i, x.testBit i = true → i < 4) : x < 16 := by
  have eq : x % 2^4 = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases e : x.testBit i with
    | false => simp
    | true => simp [h i e]
  exact eq ▸ (Nat.mod_lt x (by decide : 0 < 2^4))

theorem listed_bits {l : List ℕ} {u v : ℕ} (h : l.Perm (allMasks A u v)) :
    ∀ m ∈ l, ∀ i, m.testBit i = true → i < 4 := by
  intro m hm i hi
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ((h.trans (mask_perm _ _)).mem_iff.mp hm)
  exact ((word_bit _ _ _ _ _).mp hi).1

theorem masks_small {l : List ℕ} {u v : ℕ} (h : l.Perm (allMasks A u v)) :
    ∀ m ∈ l, m < 16 :=
  fun m hm => four_bits (listed_bits h m hm)

theorem failure_small (t : ℕ) (last : Bool) : failWord t last < 16 := by
  apply four_bits
  intro i hi
  cases last
  · simp [failWord] at hi
  · simp [failWord,dateMask,Nat.testBit_two_pow] at hi
    omega

theorem required_small {l : List ℕ} {u v : ℕ} (h : l.Perm (allMasks A u v)) (f : ℕ) :
    clearBits (coveredDates l) f < 16 := by
  apply four_bits
  intro i hi
  rw [clearBits_testBit,coveredDates_testBit,Bool.and_eq_true,List.any_eq_true] at hi
  obtain ⟨⟨m,hm,e⟩,_⟩ := hi
  exact listed_bits h m hm i e

#print axioms masks_small
#print axioms failure_small
#print axioms required_small
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
