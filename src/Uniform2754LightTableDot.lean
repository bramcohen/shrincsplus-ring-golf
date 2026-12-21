import Uniform2754LightDigitPacked

/-! UNTESTED. Separate the certificate for an upper table from the dot
product. Rows of zero arrival mass require no tariff computation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightDigitDot
noncomputable section

def TableBound (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (T : ℕ → ℕ) : Prop :=
  ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
    tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)) ≤ T x

theorem digitRows_of_table (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (limit : ℕ)
    (T : ℕ → ℕ) (bound : TableBound i q h j w T)
    (dot : 2^144 * (∑ x ∈ range ((q+1)^2),
      if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then digitArrival i q w x * T x else 0)
      ≤ limit * vDen gridUnit q w (q-w.k-w.x) 0) :
    DigitRows i q h j w limit := by
  apply digitRows_of_dot
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) dot
  intro x hx
  by_cases a : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · rw [if_pos a, if_pos a]
    by_cases z : digitArrival i q w x = 0
    · simp [z]
    · exact Nat.mul_le_mul_left _ (bound x (mem_range.mp hx) a z)
  · simp only [if_neg a, le_refl]

def TablePacked (i : Fin 3) (q : ℕ) (w : Window) (limit : ℕ) (T : ℕ → ℕ) : Prop :=
  ∃ R C : ℕ, (∀ x < (q+1)^2, T x ≤ C) ∧
    (∑ x ∈ range ((q+1)^2), digitLane i q w x) * C < R ∧
    2^144 * _root_.Alias29.Radix.unpack R
      (_root_.Alias29.Radix.encode R ((q+1)^2) (digitLane i q w) *
        _root_.Alias29.Radix.encode R ((q+1)^2) (revPrice ((q+1)^2) T))
      ((q+1)^2 - 1) ≤ limit * vDen gridUnit q w (q-w.k-w.x) 0

theorem digitRows_of_tablePacked (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (limit : ℕ)
    (T : ℕ → ℕ) (bound : TableBound i q h j w T) (packed : TablePacked i q w limit T) :
    DigitRows i q h j w limit := by
  obtain ⟨R, C, hp, big, check⟩ := packed
  have zero : ∀ x, (q+1)^2 ≤ x → digitLane i q w x = 0 := by
    intro x hx
    simp [digitLane, Nat.not_lt.mpr hx]
  rw [_root_.Uniform2754.LightDigitDot.extract (by positivity) _ _ zero hp big] at check
  apply digitRows_of_table i q h j w limit T bound
  refine le_trans (Nat.mul_le_mul_left _ (le_of_eq (sum_congr rfl ?_))) check
  intro x hx
  simp only [digitLane, mem_range.mp hx, true_and, JoinedAge.Gate.word_eq, digitArrival]
  rw [ite_mul, zero_mul]

#print axioms digitRows_of_table
#print axioms digitRows_of_tablePacked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
