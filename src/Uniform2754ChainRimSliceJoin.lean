import Uniform2754ChainRimSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

theorem Valid.slice_eq_true {f : ℕ → Bool} {a n : ℕ} (h : Valid f a (a + n)) :
    slice f a n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slice, Bool.and_eq_true]
    exact ⟨ih (fun i hlow hhigh => h i hlow (by omega)), h (a + n) (by omega) (by omega)⟩

theorem slice_of_4 {f : ℕ → Bool} {a : ℕ}
    (h0 : slice f a 20 = true) (h1 : slice f (a + 20) 20 = true)
    (h2 : slice f (a + 40) 20 = true) (h3 : slice f (a + 60) 20 = true) :
    slice f a 80 = true := by
  apply Valid.slice_eq_true
  have v0 := sliceValid h0
  have v1 : Valid f (a + 20) (a + 40) := by simpa [Nat.add_assoc] using sliceValid h1
  have v2 : Valid f (a + 40) (a + 60) := by simpa [Nat.add_assoc] using sliceValid h2
  have v3 : Valid f (a + 60) (a + 80) := by simpa [Nat.add_assoc] using sliceValid h3
  exact Valid.next (Valid.next (Valid.next v0 v1) v2) v3

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
