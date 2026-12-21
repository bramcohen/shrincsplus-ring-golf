import Uniform2754LateCensusDpPrice

/-! Collapsing equal target columns preserves the price of every list of four-bit masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

/-- Each original target selects one row. Its row weight counts all targets selecting it.
Rows with no preimage need no agreement on their fractions. -/
structure Bank.Counts (B : Bank) (n : ℕ) (column : ℕ → ℕ → ℚ) (row : ℕ → ℕ) : Prop where
  valid : ∀ z < n, row z < B.rows.length
  share : ∀ i < B.rows.length, B.weight i = ((range n).filter fun z => row z = i).card / (n : ℚ)
  agree : ∀ z < n, ∀ m < 16, B.below (row z) m = column z m

namespace Bank.Counts
variable {B : Bank} {n : ℕ} {column : ℕ → ℕ → ℚ} {row : ℕ → ℕ}
    (h : B.Counts n column row)
include h

theorem average (f g : ℕ → ℚ) (same : ∀ z < n, f (row z) = g z) :
    (B.targets.map fun i => B.weight i * f i).sum =
      ((List.range n).map fun z => (1 / (n : ℚ)) * g z).sum := by
  have indices (l : ℕ) : (List.range l).toFinset = range l := by ext; simp
  have valid : ∀ z ∈ range n, row z ∈ range B.rows.length :=
    fun z m => mem_range.mpr (h.valid z (mem_range.mp m))
  rw [Bank.targets,←List.sum_toFinset _ List.nodup_range,indices,
    ←List.sum_toFinset _ List.nodup_range,indices,←sum_fiberwise_of_maps_to valid]
  apply sum_congr rfl
  intro i mi
  rw [h.share i (mem_range.mp mi)]
  have eq (z : ℕ) (hz : z ∈ (range n).filter fun z => row z = i) : g z = f i := by
    obtain ⟨m,e⟩ := mem_filter.mp hz
    rw [←same z (mem_range.mp m),e]
  refine Eq.trans ?_ (sum_congr rfl (fun z hz => congrArg ((1 / (n : ℚ)) * ·) (eq z hz))).symm
  rw [sum_const,nsmul_eq_mul,←mul_assoc,div_eq_mul_inv,one_div]

theorem price (masks : List ℕ) (fail : ℕ) (small : ∀ m ∈ masks, m < 16) :
    bankPrice B masks fail = blockPrice column (fun _ => 1 / (n : ℚ)) (List.range n) masks fail := by
  unfold bankPrice blockPrice rawPrice
  refine congrArg (max 0) (congrArg List.sum (List.map_congr_left ?_))
  intro a _
  refine congrArg (((-1 : ℚ) ^ (unpack a).card) * ·) (h.average _ _ ?_)
  intro z hz
  refine congrArg List.prod (List.map_congr_left ?_)
  intro m hm
  exact h.agree z hz _ (lt_of_le_of_lt Nat.and_le_right (small m hm))

#print axioms price
end Bank.Counts
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
