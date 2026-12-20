import Uniform2754HighSourceOrderedEventOrdCycRead
/-!
The cut-occupied half of the cut bound, for the forced-site terms of the slice factor (danieljperry-c1).  DRAFT, checked
standalone against the texts of OrdRunGas2, 5, 6 and OrdCycRead (not built in the chain).  No `sorry`.  Additive, new names.
Pure: chain values `ZMod 2049` only.

* `Zcyc_true_le`   : `∑ g, cycWt u a m (ofFn g) true ≤ a m * O2 (Z3 u (update a m 1) (m + 1) 0)` (the second half of the
                     proof of `Zcyc_le_cut`, on its own).
* `sum_le_cycTrue` : the sum bridge restricted to slices containing the cut site `c - 1`.
* `sum_cut_le`     : both together: `∑ P, W P ≤ act (c - 1) * O2 (Z3 u (update (act ∘ (c + ·)) 2048 1) 2049 0)` whenever
                     `W P ≤ [c - 1 ∈ P] * cycWt of the reading of P`.
Use: for the first-occupied term of the slice factor at the window site `x_k` (Amine's OrdFirstOcc decomposition), put the
cut AT `x_k`, i.e. `c = x_k + 1`: the forced site is the cut site, its activity comes out in front, the sites `x_1 .. x_(k-1)`
are zeroed on the line, and the line is bounded by `Z3_le` with `f, th ≥ 1` and no floor at the forced site.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The cut-occupied half: forced-site terms -/

/-- The cut-occupied half of `Zcyc_le_cut`: the configurations with the cut site occupied weigh at most the activity of the
cut times the line gas in state `O2` with the virtual site.  For the first-occupied terms of the slice factor, put the cut
at the forced site: its activity comes out in front and no certificate value is floored at it. -/
theorem Zcyc_true_le {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    ∑ g : Fin m → Bool, cycWt u a m (List.ofFn g) true ≤ a m * (Z3 u (Function.update a m 1) (m + 1) 0).2.2 := by
  have ha' : ∀ i, 0 ≤ Function.update a m 1 i := by
    intro i
    by_cases h : i = m
    · subst h; simp
    · simp [Function.update_of_ne h, ha i]
  have hO2 := Z3st_eq_sum u (Function.update a m 1) (m + 1) 0 St.O2
  simp only [Z3st] at hO2
  rw [hO2, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have e : ∀ (b : Bool) (g : Fin m → Bool),
      List.ofFn ((Fin.snocEquiv fun _ => Bool) (b, g)) = List.ofFn g ++ [b] := by
    intro b g
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [Fin.snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [e]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have h1 := cycWt_true_le hu hu1 ha (List.ofFn g) (List.length_ofFn)
  have n1 := lineWt_nonneg hu ha' (List.ofFn g ++ [true]) 0 St.O2
  have n2 := lineWt_nonneg hu ha' (List.ofFn g ++ [false]) 0 St.O2
  have hm := ha m
  cases h : (List.ofFn g).getLastD false
  · rw [h] at h1; nlinarith
  · rw [h] at h1; nlinarith

/-- The sum bridge restricted to slices containing the cut site `c - 1`. -/
theorem sum_le_cycTrue {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (W : Finset (ZMod 2049) → ℚ)
    (hW : ∀ P, W P ≤ if c - 1 ∈ P then
      cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (rd P c 2048) true else 0) :
    ∑ P : Finset (ZMod 2049), W P ≤
      ∑ g : Fin 2048 → Bool, cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (List.ofFn g) true := by
  set A : ℕ → ℚ := fun k => act (c + (k : ZMod 2049)) with hA
  have hA0 : ∀ i, 0 ≤ A i := fun i => hact _
  set F : (Fin 2048 → Bool) × Bool → ℚ := fun q => if q.2 then cycWt u A 2048 (List.ofFn q.1) true else 0 with hF
  have hF0 : ∀ q, 0 ≤ F q := by
    intro q
    simp only [hF]
    split_ifs
    · exact cycWt_nonneg hu hA0 2048 _ _
    · exact le_rfl
  have hZ : ∑ g : Fin 2048 → Bool, cycWt u A 2048 (List.ofFn g) true = ∑ q : (Fin 2048 → Bool) × Bool, F q := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_bool]
    simp only [hF, ↓reduceIte, Bool.false_eq_true, add_zero]
  rw [hZ]
  set φ : Finset (ZMod 2049) → (Fin 2048 → Bool) × Bool := fun P =>
    ((fun i : Fin 2048 => decide (c + ((i : ℕ) : ZMod 2049) ∈ P)), decide (c - 1 ∈ P)) with hφ
  have hWF : ∀ P, W P ≤ F (φ P) := by
    intro P
    have := hW P
    simp only [hF, hφ]
    rw [ofFn_eq_rd P 2048 c]
    by_cases h : c - 1 ∈ P
    · simpa [h] using this
    · simpa [h] using this
  calc ∑ P : Finset (ZMod 2049), W P ≤ ∑ P : Finset (ZMod 2049), F (φ P) := Finset.sum_le_sum fun P _ => hWF P
    _ = ∑ q ∈ Finset.univ.image φ, F q := by
        rw [Finset.sum_image]
        intro P _ Q _ h
        exact read_inj c h
    _ ≤ ∑ q : (Fin 2048 → Bool) × Bool, F q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hF0 q

/-- Combined: slices containing the cut site, bounded by the activity of the cut times the `O2` line gas. -/
theorem sum_cut_le {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (W : Finset (ZMod 2049) → ℚ)
    (hW : ∀ P, W P ≤ if c - 1 ∈ P then
      cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (rd P c 2048) true else 0) :
    ∑ P : Finset (ZMod 2049), W P ≤
      act (c - 1) * (Z3 u (Function.update (fun k => act (c + (k : ZMod 2049))) 2048 1) 2049 0).2.2 := by
  refine (sum_le_cycTrue hu hact c W hW).trans ?_
  have := Zcyc_true_le hu hu1 (a := fun k => act (c + (k : ZMod 2049))) (fun i => hact _) 2048
  rwa [show act (c - 1) = act (c + ((2048 : ℕ) : ZMod 2049)) by rw [last_eq]]

#print axioms Zcyc_true_le
#print axioms sum_cut_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
