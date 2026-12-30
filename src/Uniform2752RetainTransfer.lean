import Uniform2752RetainDigits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Uniform2752.Retain.Delete
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def top (g m : ℕ) : ℕ := if 0 < m then 4 else if 0 < g then 2 else 1

theorem rates_cons (n g m : ℕ) (hm : m ≤ g) :
    rates (n+1) g m = top g m :: rates n (g-1) (m-1) := by
  cases g with
  | zero =>
    have : m = 0 := by omega
    simp [this, rates, top, List.replicate_succ]
  | succ g =>
    have a : min (n+1) (g+1) = min n g + 1 := by omega
    cases m with
    | zero => simp [rates, top, a, List.replicate_succ]
    | succ m =>
      have b : min (min n g + 1) (m+1) = min (min n g) m + 1 := by omega
      simp [rates, top, a, b, List.replicate_succ]

theorem positive_pick (xs : List ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ pick xs (fun _ i => f i) := by
  induction xs generalizing f with
  | nil => exact hf 0
  | cons a xs ih =>
    rw [pick]
    exact add_nonneg (ih f hf)
      (mul_nonneg (Nat.cast_nonneg _) (ih (fun i => f (i+1)) (fun i => hf _)))

theorem rates_mono (n : ℕ) {g m G M : ℕ} (hm : m ≤ g) (hM : M ≤ G)
    (hg : g ≤ G) (hle : m ≤ M) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    pick (rates n g m) (fun _ i => f i) ≤ pick (rates n G M) (fun _ i => f i) := by
  induction n generalizing g m G M f with
  | zero => simp [rates]
  | succ n ih =>
    rw [rates_cons n g m hm, rates_cons n G M hM, pick, pick]
    have ht : top g m ≤ top G M := by unfold top; split_ifs <;> omega
    have aux (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) :=
      ih (g:=g-1) (m:=m-1) (G:=G-1) (M:=M-1)
        (by omega) (by omega) (by omega) (by omega) w hw
    apply add_le_add (aux f hf)
    exact mul_le_mul (Nat.cast_le.mpr ht) (aux (fun i => f (i+1)) (fun _ => hf _))
      (positive_pick _ (fun i => f (i+1)) (fun _ => hf _)) (Nat.cast_nonneg _)

theorem picks_mono (n : ℕ) {g m G M : ℕ} (hm : m ≤ g) (hM : M ≤ G)
    (hg : g ≤ G) (hle : m ≤ M) (i : ℕ) :
    picks n g m i ≤ picks n G M i := by
  apply (Nat.cast_le (α:=ℚ)).mp
  rw [← mass_rates, ← mass_rates]
  exact rates_mono n hm hM hg hle (fun j => if j=i then 1 else 0) (by
    intro j; split <;> simp)

theorem drop_plain {n i m : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (hm : m ≤ 2) (h : check n = true) {g : ℕ} (base : m ≤ g)
    (b : ℕ) (hg : g+b ≤ 28) :
    picks n (g+b) m i ≤ 2^b * picks n g m i := by
  induction b with
  | zero => simp
  | succ b ih =>
    have one := (deletion hn hg hm hi h).1 (by omega)
    rw [Nat.add_succ, Nat.succ_sub_one] at one
    rw [pow_succ', mul_assoc]
    exact one.trans (Nat.mul_le_mul_left 2 (ih (by omega)))

theorem drop_marked {n i : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (h : check n = true) {g m : ℕ} (base : m ≤ g)
    (b : ℕ) (hg : g+b ≤ 28) (hm : m+b ≤ 2) :
    picks n (g+b) (m+b) i ≤ 4^b * picks n g m i := by
  induction b with
  | zero => simp
  | succ b ih =>
    have one := (deletion hn hg hm hi h).2 (by omega) (by omega)
    simp only [Nat.add_succ, Nat.succ_sub_one] at one
    rw [pow_succ', mul_assoc]
    exact one.trans (Nat.mul_le_mul_left 4 (ih (by omega) (by omega)))

/-- Bound the sorted assignment coefficient after x marked and y ordinary
    selections on the previous age-three population. -/
theorem transfer {n i : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (h : check n = true) {u a v b x y : ℕ}
    (hu : a ≤ u) (hv : b ≤ v) (hx : x ≤ b) (hy : y ≤ v-b)
    (tot : u+v ≤ 28) (marks : a+b ≤ 2) (both : Bool) :
    picks n (if both then u+v else u) (if both then a+b else a) i ≤
      4^x * 2^y * picks n (u+(v-(x+y))) (a+(b-x)) i := by
  let g := u+(v-(x+y))
  let m := a+(b-x)
  have mg : m ≤ g := by unfold m g; omega
  have first : picks n (if both then u+v else u) (if both then a+b else a) i ≤
      picks n (g+y+x) (m+x) i := by
    unfold g m
    cases both <;> simp only [Bool.false_eq_true, if_false, if_true] <;> apply picks_mono <;> omega
  have second := drop_marked hn hi h (g:=g+y) (m:=m) (by omega) x
    (by unfold g; omega) (by unfold m; omega)
  have third := drop_plain hn hi (by unfold m; omega : m ≤ 2) h mg y (by unfold g; omega)
  rw [mul_assoc]
  exact first.trans (second.trans (Nat.mul_le_mul_left _ third))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
