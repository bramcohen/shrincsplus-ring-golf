import Uniform2754IncompleteD1DirectFactors
import Uniform2754LatePrefixBackward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {c : ℕ} {F : ℕ → State → ℚ}

theorem seedWeight {u : ℕ} (hu : 1 < u) (q k : ℕ) :
    (q.choose k : ℚ) * ((u-1 : ℕ) : ℚ)^(q-k) / (u : ℚ)^q =
      basis u q k * (1 / ((k.factorial : ℚ) * ((u : ℚ)-1)^k)) := by
  have pos : (1 : ℚ) < u := by exact_mod_cast hu
  rw [←seed _ pos, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  by_cases le : k ≤ q
  · rw [div_pow,div_pow,one_pow,←mul_div_assoc _ 1,mul_one,div_mul_div_comm,
      ←pow_add,Nat.add_sub_of_le le]
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le)]

theorem listRange (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

theorem rootShape (hw : 1 < r.width) (h : represents r c F) (N : ℕ) :
    ∃ g, Shape c g ∧ ∀ q ≤ N, root (atLoad r q) (F q) = basis r.width q c * g q := by
  have init (k : ℕ) := h ⟨k,k,false,0,0,{}⟩
  unfold Factors at init
  choose g hg using init
  let w := fun k : ℕ => 1 / ((k.factorial : ℚ) * ((r.width : ℚ)-1)^k)
  have pos : (1 : ℚ) < r.width := by exact_mod_cast hw
  refine ⟨_,Shape.sum (range (N+1)) (fun k q => w k * g k q)
    (fun k _ => (hg k).1.scale (by unfold w; positivity)),?_⟩
  intro q hq
  unfold root
  simp only [atLoad,listRange]
  rw [Finset.mul_sum]
  symm
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) ?_).symm.trans ?_
  · intro k _ hk
    rw [mem_range] at hk
    rw [mul_left_comm,←(hg k).2.2 q]
    simp [basis,Nat.descFactorial_eq_zero_iff_lt.mpr (show q < k by omega)]
  apply Finset.sum_congr rfl
  intro k _
  rw [seedWeight hw,mul_left_comm,←(hg k).2.2 q]
  unfold w
  ring

#print axioms rootShape
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
