import Tables
namespace LocalComparison
open Finset
-- Entries 0..7 are the target owner's leaves. A strip is one full
-- residue interval of unreduced endpoint labels.
def strip (w : ℕ) (a : ℚ) (f : ℕ → ℚ) :=
  ∑ j ∈ range w, if j < 8 then f j else a
def gain (a : ℚ) (f : ℕ → ℚ) := ∑ j ∈ range 8, (f j - a)
theorem stripEq (w : ℕ) (hw : 8 ≤ w) (a : ℚ) (f : ℕ → ℚ) :
    strip w a f = w * a + gain a f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hw
  unfold strip gain
  rw [sum_range_add,sum_sub_distrib]
  have e : (∑ j ∈ range 8, if j < 8 then f j else a) = ∑ j ∈ range 8, f j :=
    sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
  rw [e]
  simp [sum_const]
  ring

def odd (a : ℚ) (c b : ℕ → ℚ) := (strip 2049 a c + strip 2049 a b)/4098
def ref (a : ℚ) (c b : ℕ → ℚ) := (strip 512 a c + 7*strip 512 a b)/4096

theorem saving (a : ℚ) (c b : ℕ → ℚ) :
    ref a c b - odd a c b = (2*gain a c + 24590*gain a b)/(4096*4098) := by
  unfold ref odd
  simp only [stripEq 512 (by decide) , stripEq 2049 (by decide)]
  norm_num
  ring

theorem dominates (a : ℚ) (c b : ℕ → ℚ)
    (hc : ∀ j < 8, a ≤ c j) (hb : ∀ j < 8, a ≤ b j) :
    odd a c b ≤ ref a c b := by
  apply sub_nonneg.mp
  rw [saving]
  have h : 0 ≤ gain a c := sum_nonneg fun j hj => sub_nonneg.mpr (hc j (mem_range.mp hj))
  have k : 0 ≤ gain a b := sum_nonneg fun j hj => sub_nonneg.mpr (hb j (mem_range.mp hj))
  positivity
#print axioms saving
#print axioms dominates
end LocalComparison
