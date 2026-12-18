import Alias29ContactsPairCharged
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed
open _root_.Alias29.Radix
variable (u b q k : ℕ) (p : Bool → ℕ) (m d : Mask) (f : Bits 4) (v : Bool)


def item (m : Mask) (P T : ℕ) (F : ℕ → ℚ) :=
  if m.Nonempty then (P:ℚ)*F 2 else 4*T*F 0 + 2*((P-T:ℕ):ℚ)*F 1

theorem itemExact (s : ℕ) (h : s < populationSize k p + 1) (F : ℕ → ℚ) :
    item m (unitCoeff u b k p m false d s) (unitCoeff u b k p m true d s) F =
      4 * resolve m (fun v a => unitCoeff u b k p m v d s * F a) := by
  unfold item resolve
  rw [Nat.cast_sub (thinSmaller u b k p m d s h)]
  split <;> ring

def invoice (F : ℕ → ℕ → ℚ) :=
  (∑ s ∈ range (populationSize k p + 1),
    item m (unitCoeff u b k p m false d s) (unitCoeff u b k p m true d s)
      (fun h => F h s)) / (4*commonUnit b k p)

theorem payExact (F : ℕ → ℕ → ℚ) :
    resolve m (fun v a => ticketPrice u b k p m v d (F a)) = invoice u b k p m d F := by
  simp only [unitEq,invoice,div_mul_eq_div_div]
  have div (Y : Bool → ℕ → ℚ) (c : ℚ) :
      resolve m Y / c = resolve m (fun v a => Y v a / c) := by
    unfold resolve;split <;> ring
  rw [←div]
  congr 1
  rw [eq_div_iff (by norm_num : (4:ℚ) ≠ 0),mul_comm]
  have series (s : Finset ℕ) (Y : ℕ → Bool → ℕ → ℚ) :
      resolve m (fun v a => ∑ i ∈ s, Y i v a) = ∑ i ∈ s, resolve m (Y i) := by
    unfold resolve;split_ifs <;> simp only [←sum_div,sum_add_distrib,sum_sub_distrib]
  rw [series _ (fun i v a => unitCoeff u b k p m v d i * F a i),mul_sum]
  apply sum_congr rfl
  intro i hi
  exact (itemExact u b k p m d i (mem_range.mp hi) (fun a => F a i)).symm

#print axioms payExact
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
