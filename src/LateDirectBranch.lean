import LateDirectFresh
import Uniform2754ChainLateProofSatComparison

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
noncomputable section
set_option maxHeartbeats 2400000

variable {u b n k : ℕ} {L R : List Packed.Pair}

private theorem safeFraction (D : ℕ) (xs : List Packed.Pair) :
    Safe (xs.map (Packed.fraction D)) := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  constructor
  · change (0:ℚ) ≤ (a false:ℚ)/D
    positivity
  · change (0:ℚ) ≤ (a true:ℚ)/D
    positivity

private theorem fixedPrefix {xs ys : List Packed.Pair}
    (same : xs.map (Packed.fraction (den u b)) = ys.map (Packed.fraction (den 16 b)))
    (le : Below (L.map (Packed.fraction (den u b))) (R.map (Packed.fraction (den 16 b)))) :
    Below ((xs ++ L).map (Packed.fraction (den u b)))
      ((ys ++ R).map (Packed.fraction (den 16 b))) := by
  rw [List.map_append, List.map_append]
  refine attach (safeFraction (den u b) xs) (safeFraction (den 16 b) R) ?_ le
  rw [same]
  exact fun _ _ _ _ => le_rfl

private theorem freshList (hu : Width u) (hb : 2 ≤ b) (m : ℕ) :
    Below ((List.replicate m (Packed.old u b)).map (Packed.fraction (den u b)))
      ((List.replicate m (Packed.old 16 b)).map (Packed.fraction (den 16 b))) := by
  rw [List.map_replicate, List.map_replicate]
  have h := LateDirect.startRate_le_sixteen hu hb
  change Below (List.replicate m (fresh u b)) (List.replicate m (fresh 16 b))
  induction m with
  | zero => exact fun _ _ _ _ => le_rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact push (freshNN ..) ⟨h,h⟩ (safeRep (freshNN ..) _) ih

theorem ratesBelow16 (hu : Width u) (hb : 2 ≤ b) (n age : ℕ) (w : Window) :
    Below ((rates u b n age w).map (Packed.fraction (den u b)))
      ((rates 16 b n age w).map (Packed.fraction (den 16 b))) := by
  have du := Packed.denPos hu b
  have ds := Packed.denPos (u := 16) (Or.inl rfl) b
  have same (a t m : ℕ) :
      (Packed.cohort (den u b) a t m).map (Packed.fraction (den u b)) =
      (Packed.cohort (den 16 b) a t m).map (Packed.fraction (den 16 b)) := by
    rw [Packed.cohortEq du (Packed.divisible ..), Packed.cohortEq ds (Packed.divisible ..)]
  have last := freshList hu hb (n-w.k-w.x-w.y-w.z)
  by_cases h : age = 1
  · simp only [rates, if_pos h]
    refine fixedPrefix ?_ (fixedPrefix (same ..) last)
    rw [List.map_replicate, List.map_replicate, Packed.scaledBand du (Packed.divisible ..) 0 0,
      Packed.scaledBand ds (Packed.divisible ..) 0 0]
  by_cases g : age = 2
  · simp only [rates, if_neg h, if_pos g]
    exact fixedPrefix (same ..) (fixedPrefix (same ..) last)
  simp only [rates, if_neg h, if_neg g, Packed.detail]
  exact fixedPrefix (same ..) (fixedPrefix (same ..) last)

theorem poolBelow16 (hu : Width u) (hb : 2 ≤ b) (n k r : ℕ) :
    Below ((Packed.pool u b n k r).map (Packed.fraction (den u b)))
      ((Packed.pool 16 b n k r).map (Packed.fraction (den 16 b))) := by
  have du := Packed.denPos hu b
  have ds := Packed.denPos (u := 16) (Or.inl rfl) b
  have same (m v : ℕ) :
      (List.replicate m (Packed.band (den u b) 0 v)).map (Packed.fraction (den u b)) =
      (List.replicate m (Packed.band (den 16 b) 0 v)).map (Packed.fraction (den 16 b)) := by
    rw [List.map_replicate, List.map_replicate, Packed.scaledBand du (Packed.divisible ..) 0 0,
      Packed.scaledBand ds (Packed.divisible ..) 0 0]
  unfold Packed.pool
  exact fixedPrefix (same ..) (fixedPrefix (same ..) (freshList hu hb _))

theorem branchBelow16 (hu : Width u) (hL : L.length ≤ n) (hR : R.length ≤ n)
    (le : Below (L.map (Packed.fraction (den u b))) (R.map (Packed.fraction (den 16 b))))
    (H : ℕ → ℕ → ℕ) :
    (Packed.branch u b n k L H : ℚ) / Packed.scale u b n 1 ≤
    (Packed.branch 16 b n k R H : ℚ) / Packed.scale 16 b n 1 := by
  let F := fun a l => (Packed.bump b n k H a l : ℚ) / (denominator b n * 1 : ℕ)
  have x := le F (fun _ _ => by unfold F; positivity) 0 0
  rw [Packed.scheduleNat L n _ (denominator b n * 1) (Packed.denPos hu b) hL F
      (Packed.bump b n k H) (by intros; rfl),
    Packed.scheduleNat R n _ (denominator b n * 1) (Packed.denPos (Or.inl rfl) b) hR F
      (Packed.bump b n k H) (by intros; rfl)] at x
  simpa only [Packed.branch, Packed.scale, Nat.cast_mul, Nat.cast_pow, div_mul_eq_div_div] using x

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
