import Uniform2754ChainRimSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

theorem Valid.slice_eq_true {f : ℕ → Bool} {a n : ℕ} (h : Valid f a (a + n)) :
    slice f a n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slice, Bool.and_eq_true]
    exact ⟨ih (fun i hlow hhigh => h i hlow (by omega)), h (a + n) (by omega) (by omega)⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
