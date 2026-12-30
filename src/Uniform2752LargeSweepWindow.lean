import Uniform2752LargeSweepIncoming

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- Undo a nonnegative displacement before looking up a residue. -/
def rewind (z shift : ℕ) := (z + (2049 - shift % 2049)) % 2049

theorem rewind_eq {z shift a : ℕ} (h : z % 2049 = (a + shift) % 2049) :
    rewind z shift = a % 2049 := by
  have k : shift % 2049 < 2049 := Nat.mod_lt _ (by decide)
  rw [rewind,Nat.add_mod,h,← Nat.add_mod,add_assoc]
  have step : (shift + (2049 - shift % 2049)) % 2049 = 0 := by
    rw [Nat.add_mod,← Nat.add_mod_mod]
    omega
  rw [Nat.add_mod,step,add_zero,Nat.mod_mod]

def suffixCell (J : ℕ → ℕ → ℚ) (k b z : ℕ) :=
  J (k+10) (rewind (512*b+z) (if b < 2^k then 3*2^(k+8) else 0))

def suffixStart (J : ℕ → ℕ → ℚ) (guard : Bool) (z : ℕ) :=
  if guard then max (J 9 z) (J 9 (rewind z 384)) else 0

/-- k counts ordinary rows through lag k+9. Each step removes
one oldest bit before reading the shorter suffix. -/
def suffixTable (J : ℕ → ℕ → ℚ) (guard : Bool) (z : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => suffixStart J guard z
  | k+1, b => suffixTable J guard z k (b % 2^k) + suffixCell J k b z

theorem suffix_unroll (J : ℕ → ℕ → ℚ) (guard : Bool) (z k b : ℕ) :
    suffixTable J guard z k (b % 2^k) =
      suffixStart J guard z + ∑ i ∈ range k, suffixCell J i (b % 2^(i+1)) z := by
  induction k with
  | zero => simp [suffixTable]
  | succ k ih =>
    rw [suffixTable,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k)),ih,
      sum_range_succ,add_assoc]

theorem suffix_upper (J : ℕ → ℕ → ℚ) (guard : Bool) (z k b : ℕ) (initial M : ℚ)
    (cost : ℕ → ℚ) (first : initial ≤ suffixStart J guard z)
    (each : ∀ i < k, cost i ≤ suffixCell J i (b % 2^(i+1)) z)
    (table : ∀ j < 2^k, suffixTable J guard z k j ≤ M) :
    initial + ∑ i ∈ range k, cost i ≤ M := by
  have bound := table (b % 2^k) (Nat.mod_lt b (by positivity))
  rw [suffix_unroll] at bound
  exact (add_le_add first (sum_le_sum fun i hi => each i (mem_range.mp hi))).trans bound

#print axioms suffix_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
