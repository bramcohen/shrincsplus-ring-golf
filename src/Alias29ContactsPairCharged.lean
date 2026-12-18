import Alias29ContactsPairWidth
import Alias29ContactsPairShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10800
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (d : Mask)
def allocation (m : Mask) (P T : ℕ) (F : ℕ → ℚ) :=
  if m.Nonempty then ((P+T:ℕ):ℚ)*F 2
  else 8*T*F 0 + 4*((P-T:ℕ):ℚ)*F 1

theorem allocationExact (i : ℕ) (h : i < populationSize k n + 1) (F : ℕ → ℚ) :
    allocation m (unitCoeff u b k n m false d i) (unitCoeff u b k n m true d i) F =
      8 * resolve m (fun v a => unitCoeff u b k n m v d i * F a) := by
  unfold allocation resolve
  rw [Nat.cast_add,Nat.cast_sub (thinSmaller u b k n m d i h)]
  split <;> ring

def coefficient (coarse : Bool) (v : Bool) (i : ℕ) := if coarse then
    fullCoeff u b k n m v i else unitCoeff u b k n m v d i

def tagged (coarse : Bool) (i : ℕ) (F : ℕ → ℚ) :=
  allocation m (coefficient u b k n m d coarse false i) (coefficient u b k n m d coarse true i) F

theorem allocationUpper (coarse : Bool) (i : ℕ) (h : i < populationSize k n+1)
    (F : ℕ → ℚ) (pos : ∀ a,0 ≤ F a) :
    8 * resolve m (fun v a => unitCoeff u b k n m v d i * F a) ≤ tagged u b k n m d coarse i F := by
  rw [←allocationExact _ _ _ _ _ _ _ h]
  cases coarse
  · exact le_rfl
  simp only [tagged,coefficient,↓reduceIte,allocation]
  have z := unitLe u b k n m true d i h
  have a := unitLe u b k n m false d i h
  split
  · apply mul_le_mul_of_nonneg_right _ (pos 2)
    exact_mod_cast Nat.add_le_add a z
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (pos 0)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (pos 1)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have l := diffLe u b k n m d i h
  rw [Nat.cast_sub (thinSmaller _ _ _ _ _ _ _ h)]
  apply le_trans l
  rw [sub_le_iff_le_add]
  exact_mod_cast (show ∀ x y : ℕ, x ≤ x-y+y from by intros;omega) (fullCoeff u b k n m false i) (fullCoeff u b k n m true i)

theorem resolveSeries (s : Finset ℕ) (Y : ℕ → Bool → ℕ → ℚ) :
    resolve m (fun v a => ∑ i ∈ s, Y i v a) = ∑ i ∈ s, resolve m (Y i) := by
  unfold resolve;split_ifs <;> simp only [←sum_div,sum_add_distrib,sum_sub_distrib]

def envelope (coarse : Bool) (F : ℕ → ℕ → ℚ) :=
  (∑ i ∈ range (populationSize k n + 1), tagged u b k n m d coarse i (fun a => F a i)) /
    (8*commonUnit b k n)

theorem envelopeUpper (coarse : Bool) (F : ℕ → ℕ → ℚ) (pos : ∀ a i, 0 ≤ F a i) :
    resolve m (fun v a => ticketPrice u b k n m v d (F a)) ≤ envelope u b k n m d coarse F := by
  simp only [unitEq]
  rw [←resolveDiv,envelope,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by unfold commonUnit;positivity)
  rw [le_div_iff₀' (by norm_num : (0:ℚ)<8),
    resolveSeries m _ (fun i v a => unitCoeff u b k n m v d i * F a i),mul_sum]
  apply sum_le_sum
  intro i hi
  exact allocationUpper u b k n m d coarse i (mem_range.mp hi) _ (fun a => pos a i)
#print axioms envelopeUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
