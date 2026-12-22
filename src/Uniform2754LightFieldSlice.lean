import Uniform2754LightCapField

/-! UNTESTED. Independent `(k, x)` slices of a field check. `sliceField f q g t k x` is the inner maximum of
`liveField` at fixed `k` and `x` (the `y` and `z` ranges); `liveField_le_slices` splits `liveField f q g t <= a`
into one statement per `(k, x)` through `peakRange_le`. `checkSlice` is the cap check of one slice,
`checkFieldCap_slices` splits `checkFieldCap` into those slices, and the boolean `checkFieldSlices` (slices
outside the live `k`, `x` ranges are skipped) is equivalent to `checkFieldCap`, so the 96 + 48 tail fields and
the 24 root fields can be checked slice by slice and in parallel. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def sliceField (f : Bool → Window → ℕ) (q g t k x : ℕ) :=
  peakRange (tagMin (t/4%4)) (q-k-x) fun y =>
    peakRange (tagMin (t%4)) (q-k-x-y) fun z =>
      f (decide (3 ≤ g)) (tagged t k x y z)

theorem liveField_le_slices (f : Bool → Window → ℕ) (q g t a : ℕ) :
    liveField f q g t ≤ a ↔
      ∀ k, g%3 ≤ k → k ≤ groupEnd q g → ∀ x, tagMin (t/16) ≤ x → x ≤ q-k →
        sliceField f q g t k x ≤ a := by
  simp only [liveField, sliceField, peakRange_le]

def checkSlice (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (g t a k x : ℕ) :=
  sliceField (capFailure q D p f a) q g t k x == 0

theorem checkFieldCap_slices (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (g t a : ℕ) :
    checkFieldCap q D p f g t a = true ↔
      ∀ k, g%3 ≤ k → k ≤ groupEnd q g → ∀ x, tagMin (t/16) ≤ x → x ≤ q-k →
        checkSlice q D p f g t a k x = true := by
  have z (n : ℕ) : n = 0 ↔ n ≤ 0 := by omega
  simp only [checkFieldCap, checkSlice, beq_iff_eq, z, liveField_le_slices]

def checkFieldSlices (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (g t a : ℕ) :=
  (List.range (groupEnd q g + 1)).all fun k => (List.range (q-k+1)).all fun x =>
    decide (k < g%3 ∨ x < tagMin (t/16)) || checkSlice q D p f g t a k x

theorem checkFieldSlices_iff (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (g t a : ℕ) :
    checkFieldSlices q D p f g t a = true ↔ checkFieldCap q D p f g t a = true := by
  rw [checkFieldCap_slices]
  simp only [checkFieldSlices, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h k hk1 hk2 x hx1 hx2
    rcases h k (by omega) x (by omega) with c | c
    · omega
    · exact c
  · intro h k hk x hx
    by_cases c : k < g%3 ∨ x < tagMin (t/16)
    · exact Or.inl c
    · exact Or.inr (h k (by omega) (by omega) x (by omega) (by omega))

theorem fit_le_of_slices (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (g t a : ℕ)
    (hg : g < 6) (ht : t < 64) (ok : checkFieldSlices q D p f g t a = true) :
    fit q D p f g (4+t) ≤ a :=
  (checkFieldCap_iff q D p f g t a hg ht).mp ((checkFieldSlices_iff q D p f g t a).mp ok)

#print axioms liveField_le_slices
#print axioms checkFieldCap_slices
#print axioms checkFieldSlices_iff
#print axioms fit_le_of_slices
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
