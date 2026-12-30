import Uniform2752InteriorJ3Sweep

/-! The packed running maximum (InteriorLoadBound2752 section 5.1). `Packs P F`:
the packed rows `P` hold in lane `r` the rows of `F r`, each below `2 ^ V`.
`absorb_spec`: folding entries into the running maximum by `pmaxW` packs the
reference `vmax` fold. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef

structure Packs (W V n : Nat) (R : List Nat) (P : List Nat) (F : Nat → List Nat) : Prop where
  len : P.length = n
  flen : ∀ r ∈ R, (F r).length = n
  rows : ∀ jj < n, P.getD jj 0 = pk W (R.map fun r => (F r).getD jj 0)
  bound : ∀ r ∈ R, ∀ jj < n, (F r).getD jj 0 < 2 ^ V

def absorbP (W NL : Nat) (best : List Nat) (T : List (Nat × List Nat)) : List Nat :=
  T.foldl (fun b e => List.zipWith (pmaxW W NL) b e.2) best

theorem map_zip_max (R : List Nat) (f g : Nat → Nat) :
    List.zipWith max (R.map f) (R.map g) = R.map fun r => max (f r) (g r) := by
  induction R with
  | nil => rfl
  | cons r R ih => simp [ih]

theorem packs_max (W V n : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (R : List Nat) (P Q : List Nat)
    (F G : Nat → List Nat) (hP : Packs W V n R P F) (hQ : Packs W V n R Q G) :
    Packs W V n R (List.zipWith (pmaxW W R.length) P Q) fun r => vmax (F r) (G r) := by
  have pw : 2 ^ V ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by simp [hP.len, hQ.len], fun r hr => by simp [vmax, hP.flen r hr, hQ.flen r hr], ?_, ?_⟩
  · intro jj hj
    rw [getD_zipWith _ _ _ (by rw [hP.len, hQ.len]) jj (by rw [hP.len]; exact hj), hP.rows jj hj,
      hQ.rows jj hj]
    have := pk_max W (R.map fun r => (F r).getD jj 0) (R.map fun r => (G r).getD jj 0) hW (by simp)
      (fun x hx => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact lt_of_lt_of_le (hP.bound r hr jj hj) pw)
      (fun x hx => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact lt_of_lt_of_le (hQ.bound r hr jj hj) pw)
    rw [List.length_map] at this
    rw [this, map_zip_max]
    congr 1
    apply List.map_congr_left
    intro r hr
    unfold vmax
    rw [getD_zipWith _ _ _ (by rw [hP.flen r hr, hQ.flen r hr]) jj (by rw [hP.flen r hr]; exact hj)]
  · intro r hr jj hj
    unfold vmax
    rw [getD_zipWith _ _ _ (by rw [hP.flen r hr, hQ.flen r hr]) jj (by rw [hP.flen r hr]; exact hj)]
    exact max_lt (hP.bound r hr jj hj) (hQ.bound r hr jj hj)

theorem absorb_spec (W V n : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (R : List Nat)
    (LV : Nat → Nat → List Nat) : ∀ (T : List (Nat × List Nat)) (best : List Nat) (B : Nat → List Nat),
    Packs W V n R best B → (∀ e ∈ T, Packs W V n R e.2 fun r => LV r e.1) →
    Packs W V n R (absorbP W R.length best T)
      fun r => (T.map (·.1)).foldl (fun acc g => vmax acc (LV r g)) (B r) := by
  intro T
  induction T with
  | nil => intro best B h _; exact h
  | cons e T ih =>
    intro best B h hT
    unfold absorbP
    simp only [List.foldl_cons, List.map_cons]
    exact ih _ (fun r => vmax (B r) (LV r e.1))
      (packs_max W V n hW hV R best e.2 B (fun r => LV r e.1) h (hT e (by simp)))
      fun e' he' => hT e' (by simp [he'])

end Uniform2752InteriorJ3
