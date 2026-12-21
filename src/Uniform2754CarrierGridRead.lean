import Uniform2754CarrierGridScale

/-! The sixteen rank columns share a single width bound. Equality of
packed subset sums suffices for the coefficient identities. -/
namespace Uniform2754.CarrierGrid
open Finset Alias29.Radix
set_option maxHeartbeats 1500000

abbrev Column := Finset (Fin 4)
def total (v : Column → ℕ) (S : Column) :=
  ∑ M : Column, if S ⊆ M then v M else 0

theorem read_total {b n m : ℕ} {v : Column → ℕ}
    (room : 16*m < 2^b) (fit : ∀ M, low b m n (v M) = true)
    (S : Column) (i : ℕ) (hi : i < n) :
    unpack (2^b) (total v S) i =
      ∑ M : Column, if S ⊆ M then unpack (2^b) (v M) i else 0 := by
  have sm : m < 2^b := by omega
  unfold total
  rw [unpack_sum]
  · refine sum_congr rfl fun M _ => ?_
    split
    · rfl
    · clear hi
      induction i with
      | zero => simp [unpack]
      | succ i ih => simpa [unpack] using ih
  · intro j hj
    have card : (univ : Finset Column).card = 16 := by
      simp [Column,Fintype.card_finset]
    apply lt_of_le_of_lt _ room
    calc
      _ ≤ ∑ _M : Column, m := by
        refine sum_le_sum fun M _ => ?_
        split
        · exact low_bound sm (fit M) j (by omega)
        · have z : low b m n 0 = true := by simp [low]
          exact low_bound sm z j (by omega)
      _ = 16*m := by rw [sum_const,card,smul_eq_mul]

#print axioms read_total
end Uniform2754.CarrierGrid
