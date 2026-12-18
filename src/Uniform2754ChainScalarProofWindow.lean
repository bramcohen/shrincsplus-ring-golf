import Uniform2754ChainScalarProofTransfer
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

def Quoted (R : Rates) (G : Kernel) :=
  ∀ k j, k+j ≤ 10 → ∀ i ≤ k+j, eg x j * R k j i ≤ G k j i * scale k j

theorem priceNN (G : Kernel) (k j i : ℕ) : 0 ≤ G k j i * scale k j := by
  have := xp
  unfold scale
  positivity

theorem nextNN (G : Kernel) (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i) (k : ℕ) :
    0 ≤ next G f k := by
  exact sum_nonneg fun i _ => mul_nonneg (sum_nonneg fun j _ => priceNN G k j i) (nn i)

theorem transfer {R : Rates} {G : Kernel} (a : Upper R) (q : Quoted R G)
    (k n : ℕ) (hk : k ≤ n) (f : ℕ → ℕ → ℚ) (g : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ g i)
    (cap : ∀ j, k+j ≤ 10 → ∀ i ≤ k+j, f j i ≤ g i) :
    (∑ j ∈ range (11-n), run R (f j) k j) ≤ next G g k := by
  unfold next
  simp_rw [sum_mul]
  rw [sum_comm (s:=range 11)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show 11-n ≤ 11-k by omega))
    (fun j _ _ => sum_nonneg fun i _ => mul_nonneg (priceNN G k j i) (nn i)))
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have H : k+j ≤ 10 := by omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show k+j+1 ≤ 11 by omega))
    (fun i _ _ => mul_nonneg (priceNN G k j i) (nn i)))
  apply sum_le_sum
  intro i hi
  have si := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (mul_le_mul_of_nonneg_left (cap j H i si)
    (mul_nonneg (egNN _) (a.nn k j i si))).trans
      (mul_le_mul_of_nonneg_right (q k j H i si) (nn i))

def window (R : Rates) :=
  ∑ k ∈ range 11,eg x k *
    ∑ j ∈ range (11-k),run R (fun i => ∑ l ∈ range (11-(k+j)),run R guard i l) k j

theorem window_le {R : Rates} {G : Kernel} (a : Upper R) (q : Quoted R G) :
    window R ≤ ∑ k ∈ range 11, x^k / k.factorial * next G (next G guard) k := by
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (egNN k)
  apply transfer a q k k le_rfl _ _ (nextNN _ guard guardNN)
  intro j _ i hi
  exact transfer a q i (k+j) hi (fun _ => guard) guard guardNN (by intros; exact le_rfl)

theorem priced {R : Rates} {G : Kernel} (a : Upper R) (q : Quoted R G) (eq : Matches G) :
    window R + overflow R < 1/2^25 := by
  apply lt_of_le_of_lt _ (bound eq)
  rw [←rs_eq (fun n => tailTerm (n+11)) 67]
  exact add_le_add (window_le a q) (overflow_le a)
#print axioms priced
end Uniform2754.ChainScalarProof
