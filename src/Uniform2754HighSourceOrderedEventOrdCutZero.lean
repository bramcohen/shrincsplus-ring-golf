import Uniform2754HighSourceOrderedEventOrdSliceAssembly
/-!
The cut bound at a cut site of activity zero (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdSliceAssembly (`cutB`, `cutB_le_cert`'s ingredients `Z3_le_rel`, `Pf`).

`cutB_le_cert_zero` : when the activity of the cut site `c - 1` is `0` there is no end clause: the occupied-cut term is `0 * O2B`, so
`cutB u act c <= Pf f 2048 0` from the relative certificate conditions along the line alone.  This is the s16 case (background
activity `0`), where the end clause `f 2048 <= act (c - 1) * th 2049` of `cutB_le_cert` cannot hold.
`cutB_le_cert_zero'` : the same bound read as `(1 + act (c - 1) * th 0) * Pf f 2048 0` (the shape of `cutB_le_cert`), so both
cases feed the same consumer.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem cutB_le_cert_zero {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049) (hf : ∀ j, j ≤ 2048 → 1 ≤ f j) (hth : ∀ j, j ≤ 2049 → 1 ≤ th j)
    (hz : act (c - 1) = 0)
    (hO : ∀ j : ℕ, j < 2048 → 1 + act (c + (j : ZMod 2049)) * th (j + 1) ≤ th j * f j)
    (hE : ∀ j : ℕ, j < 2048 → f (j + 1) + u * act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049)) * th (j + 2) ≤
      f j * f (j + 1)) :
    cutB u act c ≤ Pf f 2048 0 := by
  have hA0 : ∀ i, 0 ≤ (fun k : ℕ => act (c + (k : ZMod 2049))) i := fun i => hact _
  have hf' : ∀ j, 0 ≤ j → j ≤ 0 + 2048 → 1 ≤ f j := fun j _ hj => hf j (by omega)
  have hth' : ∀ j, 0 ≤ j → j ≤ 0 + 2048 + 1 → 1 ≤ th j := fun j _ hj => hth j (by omega)
  have hO' : ∀ j : ℕ, 0 ≤ j → j < 0 + 2048 → 1 + (fun k : ℕ => act (c + (k : ZMod 2049))) j * th (j + 1) ≤ th j * f j :=
    fun j _ hj => hO j (by omega)
  have hE' : ∀ j : ℕ, 0 ≤ j → j < 0 + 2048 → f (j + 1) + u * (fun k : ℕ => act (c + (k : ZMod 2049))) j *
      (fun k : ℕ => act (c + (k : ZMod 2049))) (j + 1) * th (j + 2) ≤ f j * f (j + 1) :=
    fun j _ hj => hE j (by omega)
  have h1 := Z3_le_rel hu hA0 2048 0 hf' hth' hO' hE'
  unfold cutB
  rw [hz, zero_mul, add_zero]
  exact h1.1

theorem cutB_le_cert_zero' {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049) (hf : ∀ j, j ≤ 2048 → 1 ≤ f j) (hth : ∀ j, j ≤ 2049 → 1 ≤ th j)
    (hz : act (c - 1) = 0)
    (hO : ∀ j : ℕ, j < 2048 → 1 + act (c + (j : ZMod 2049)) * th (j + 1) ≤ th j * f j)
    (hE : ∀ j : ℕ, j < 2048 → f (j + 1) + u * act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049)) * th (j + 2) ≤
      f j * f (j + 1)) :
    cutB u act c ≤ (1 + act (c - 1) * th 0) * Pf f 2048 0 := by
  have h := cutB_le_cert_zero hu hu1 hact c hf hth hz hO hE
  rw [hz, zero_mul, add_zero, one_mul]
  exact h

#print axioms cutB_le_cert_zero
#print axioms cutB_le_cert_zero'
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
