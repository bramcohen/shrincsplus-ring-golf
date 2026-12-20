import Uniform2754CarrierFifthBucket

/-! The least physical table may use any cheaper price at a live
shape. Only feasible reuse and displacement pairs need grid checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2000000

theorem shift_bins (xs : List Shape) (B : Shape → ℚ) (i t d : ℕ) (nd : xs.Nodup) :
    menuPrice false ((xs.map fun σ => (σ,B σ)).map rowBlock) i t d =
      ∑ σ ∈ xs.toFinset, rate i t d σ * B σ := by
  induction xs with
  | nil => simp [menuPrice]
  | cons x xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.map_cons,List.toFinset_cons,sum_insert (by simpa using ne)]
    unfold menuPrice at *
    rw [List.map_cons,List.sum_cons,ih tail,shift_scale]
    simp only [rowBlock,massOf,shapeOf,unitOf,one_mul]

theorem menu_bound (m : ℕ) (B : Census → Shape → ℚ) (p : Census) (t d : ℕ) (rs : List Bundle)
    (cover : ∀ σ ∈ shapesUpTo m, 0 < B p σ → rate p.centers t d σ ≠ 0 →
      B p σ * 2^672 ≤ quote rs p.centers σ) :
    menuPrice false (((binTable m B).step 16).menu p) p.centers t d * 2^672 ≤
      raw rs p.centers t d := by
  refine le_trans ?_ (quote_le (shapesUpTo m).toFinset rs p.centers t d)
  rw [show ((binTable m B).step 16).menu p = ((shapesUpTo m).map fun σ =>
      (σ,max (B p σ) 0)).map rowBlock from rfl,shift_bins _ _ _ _ _ (OnePool.shapes_distinct m),sum_mul]
  refine sum_le_sum fun σ hσ => ?_
  by_cases live : rate p.centers t d σ = 0
  · simp [live]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rate_nn _ _ _ _)
  by_cases pos : 0 < B p σ
  · rw [max_eq_left pos.le]
    exact cover σ (List.mem_toFinset.mp hσ) pos live
  · rw [max_eq_right (le_of_not_gt pos),zero_mul]
    exact quote_nn _ _ _

variable {n : ℕ}

theorem covered (l : Label n) (m : ℕ) (B : Census → Shape → ℚ) (T : Table) (rs : List Bundle)
    (ok : ∀ r ∈ rs, r.a ≤ n-1)
    (fit : ∀ t ≤ l.hi, ∀ d, l.part.i+max l.lo t+d < n → Fits l rs t d)
    (cover : ∀ p ∈ censusesUpTo m, T p ≠ 0 → l.segment.containsState p →
      ∀ t ≤ Moments.demand p, ∀ d, p.load+d < n →
        ∀ σ ∈ shapesUpTo m, 0 < B p σ → rate p.centers t d σ ≠ 0 →
          B p σ * 2^672 ≤ quote rs p.centers σ) :
    l.segment.Covered ((binTable m B).step 16) T := by
  intro p hp live hg t ht d hd
  have pay := menu_bound m B p t d rs (cover p (List.mem_toFinset.mp hp) live hg t ht d hd)
  have hc : p.centers=l.part.i := hg.1
  have low : l.lo ≤ Moments.demand p := hg.2.1
  have high : Moments.demand p ≤ l.hi := hg.2.2
  have valid := fit t (ht.trans high) d (by
    unfold Census.load at hd
    unfold Moments.demand at ht low
    omega)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^672)
  refine pay.trans ?_
  rw [hc]
  exact raw_price l rs t d ok valid

#print axioms covered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
