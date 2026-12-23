import Uniform2754LightFeePascal

/-! UNTESTED. The first n outputs use only the first n inputs.
Generate the low-rank values together, with one difference step per
column. The same six rows serve every gap and every mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Pool Signed Reentry.Uniform2754.HighSource.Rolling RimArithmetic

namespace BareStrip

def strip : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n+1, xs => read xs 0 :: strip n (delta xs)

theorem shift (n : ℕ) (xs : List ℤ) : power n (delta xs) = power (n+1) xs := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg delta ih

theorem strip_read (n i : ℕ) (xs : List ℤ) (h : i < n) :
    read (strip n xs) i = read (power i xs) 0 := by
  induction n generalizing i xs with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [strip, read, ih i (delta xs) (by omega), shift]

theorem take_read (n i : ℕ) (xs : List ℤ) (h : i < n) :
    read (xs.take n) i = read xs i := by
  induction n generalizing i xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases i with
      | zero => rfl
      | succ i => exact ih i xs (by omega)

theorem take_power (n i k : ℕ) (xs : List ℤ) (h : i+k < n) :
    read (power k (xs.take n)) i = read (power k xs) i := by
  induction k generalizing i with
  | zero => exact take_read n i xs (by omega)
  | succ k ih =>
    rw [power, power, step, step, ih (i+1) (by omega), ih i (by omega)]

def row (q c : ℕ) :=
  let n := q-c+1
  strip n (((lookup candidate78 c).map Int.ofNat).take n)

theorem row_eq (q c i : ℕ) (hi : i ≤ q-c) :
    (read (row q c) i).toNat = nums c i := by
  simp only [row, nums]
  rw [strip_read (q-c+1) i _ (by omega), take_power (q-c+1) 0 i _ (by omega)]

#print axioms row_eq
end BareStrip
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open PhysicalSum.ChainRim.Duty.LatePair.Joint

def feeBare (q c i : ℕ) :=
  (PhysicalSum.ChainRim.read (PhysicalSum.ChainRim.BareStrip.row q c) i).toNat

theorem feeBare_eq (q c : ℕ) (hc : c < 6) (i : ℕ) (hi : i ≤ q-c) :
    feeBare q c i = bare c i := by
  rw [feeBare, PhysicalSum.ChainRim.BareStrip.row_eq q c i hi, bare, if_neg (not_le.mpr hc)]

#print axioms feeBare_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
