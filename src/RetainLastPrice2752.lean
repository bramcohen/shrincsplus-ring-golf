import RetainLastBucket2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.LastBucket2752
open Contacts Paths
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

def signed (A : Catalogue) (s l y j : ℕ) (m : Fin 16) :=
  signedAt (fun x => LastBucket2752.projectedWord (A x) s l y) m j

def base (b s l y : ℕ) :=
  (16*radix b)^s * ((16*radix b)*4096)^(l+y) * radix b

def price (A : Catalogue) (b unit s l y j : ℕ) (m : Fin 16) :=
  upwards (signed A s l y j m) (base b s l y) unit

theorem signed_eq {A : Catalogue} {u : ℕ} {b : Fin 11} (ok : Listed A u b 1)
    {q j s l y : ℕ} (hq : q ≤ 28) (h : s+l+y=q) (hj : j ≤ q) (m : Fin 16) :
    numerator A false q l y j m =
      signed A s l y j m * ((q.choose y * (q-y).choose l : ℕ) : ℤ) := by
  unfold numerator signed signedAt
  generalize List.finRange 16 = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, add_mul,
      digit (ok x) hq h hj, Nat.cast_mul, mul_assoc]

private theorem ceiling_le (a d n : ℕ) (hd : 0 < d) :
    (a+(d-1))/d ≤ n ↔ a ≤ n*d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

private theorem positive_mul (z : ℤ) (k : ℕ) :
    (z * (k:ℤ)).toNat = z.toNat * k := by
  by_cases h : 0 ≤ z
  · have e := mul_nonneg h (Int.natCast_nonneg k)
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg e, Nat.cast_mul, Int.toNat_of_nonneg h]
  · have e := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Int.natCast_nonneg k)
    rw [Int.toNat_of_nonpos e, Int.toNat_of_nonpos (le_of_not_ge h), zero_mul]

theorem cancel (z : ℤ) (unit d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    upwards (z*k) (d*k) unit = upwards z d unit := by
  unfold upwards
  rw [positive_mul, Nat.mul_right_comm z.toNat k unit]
  have eq (n : ℕ) :
      (z.toNat*unit*k+(d*k-1))/(d*k) ≤ n ↔ (z.toNat*unit+(d-1))/d ≤ n := by
    rw [ceiling_le _ _ _ (Nat.mul_pos hd hk), ceiling_le _ _ _ hd, ← Nat.mul_assoc,
      Nat.mul_le_mul_right_iff hk]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem final_eq {A : Catalogue} {u : ℕ} {b : Fin 11} (ok : Listed A u b 1)
    {q j s l y : ℕ} (hq : q ≤ 28) (h : s+l+y=q) (hj : j ≤ q) (unit : ℕ) (m : Fin 16) :
    finalCost A b.val unit q l y j m = price A b.val unit s l y j m := by
  have e : unitScale b.val q l y = base b.val s l y * (q.choose y * (q-y).choose l) := by
    unfold unitScale base
    rw [show q-l-y = s by omega]
    ac_rfl
  have pos := (Paths.limits b.val).1
  rw [finalCost, signed_eq ok hq h hj, e, price]
  apply cancel
  · unfold base
    positivity
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.LastBucket2752
