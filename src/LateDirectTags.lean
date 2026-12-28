import LateDirectPageOrder

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

structure Raises (a : ℕ) (w v : Window) : Prop where
  k : w.k = v.k
  x : w.x = v.x
  y : w.y = v.y
  z : w.z = v.z ∨ (a = 2 ∧ w.z ≤ v.z)
  tx : w.tx ≤ v.tx
  ty : w.ty ≤ v.ty
  tz : w.tz ≤ v.tz

variable {u b n a : ℕ} {w v : Window}

theorem safe (D : ℕ) (xs : List Packed.Pair) : Safe (xs.map (Packed.fraction D)) := by
  intro p hp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  constructor
  · change (0:ℚ) ≤ (r false:ℚ)/D
    positivity
  · change (0:ℚ) ≤ (r true:ℚ)/D
    positivity

theorem cohort (D j m : ℕ) {p q : ℕ} (le : p ≤ q) :
    Below ((Packed.cohort D j p m).map (Packed.fraction D))
      ((Packed.cohort D j q m).map (Packed.fraction D)) := by
  cases m with
  | zero => exact fun _ _ _ _ => le_rfl
  | succ m =>
    simp only [Packed.cohort, List.map_cons]
    refine push ?_ ?_ (safe D _) (fun _ _ _ _ => le_rfl)
    · constructor
      · change (0:ℚ) ≤ (Packed.band D j (budget p) false:ℚ)/D
        positivity
      · change (0:ℚ) ≤ (Packed.band D j (budget p) true:ℚ)/D
        positivity
    have aux (i : Bool) : Packed.band D j (budget p) i ≤ Packed.band D j (budget q) i := by
      unfold Packed.band
      apply Nat.mul_le_mul_right
      unfold budget
      split_ifs <;> omega
    constructor
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (aux false)) (by positivity)
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (aux true)) (by positivity)

theorem older (hu : Width u) (hb : b < 11) {m x y : ℕ} (xy : x ≤ y) (ym : y ≤ m) :
    Below ((Packed.cohort (den u b) 3 2 x ++ List.replicate (m-x) (Packed.old u b)).map
        (Packed.fraction (den u b)))
      ((Packed.cohort (den u b) 3 2 y ++ List.replicate (m-y) (Packed.old u b)).map
        (Packed.fraction (den u b))) := by
  let p : Window := ⟨0,0,0,x,0,0,2⟩
  let q : Window := ⟨0,0,0,y,0,0,2⟩
  have c : Covers m 2 p q := ⟨by simpa [q] using ym,rfl,rfl,rfl,Or.inr (Or.inl ⟨rfl,rfl,rfl,xy⟩)⟩
  have h := gridLe hu hb c
  rw [← Packed.detailEq u b m p (Packed.denPos hu b)] at h
  simpa [rates, Packed.detail, p, q, Packed.cohort] using h

theorem rates_le (hu : Width u) (hb : b < 11) (r : Raises a w v)
    (hv : v.k+v.x+v.y+v.z ≤ n) :
    Below ((rates u b n a w).map (Packed.fraction (den u b)))
      ((rates u b n a v).map (Packed.fraction (den u b))) := by
  by_cases one : a = 1
  · have z := r.z.resolve_right (by omega)
    simp only [rates, if_pos one, r.k, r.x, r.y, z]
    exact fun _ _ _ _ => le_rfl
  by_cases two : a = 2
  · have z : w.z ≤ v.z := by rcases r.z with h|h <;> omega
    simp only [rates,if_neg one,if_pos two,r.k,r.x,r.y]
    have h := older hu hb (m:=n-v.k-v.x-v.y) z (by omega)
    simp only [List.map_append] at h ⊢
    refine attach (safe _ _) ?_ (cohort _ _ _ r.ty) h
    rw [← List.map_append]
    exact safe _ _
  have z := r.z.resolve_right (by omega)
  simp only [rates,if_neg one,if_neg two,Packed.detail,r.k,r.x,r.y,z,List.map_append]
  refine attach (safe _ _) ?_ (cohort _ _ _ r.ty) ?_
  · rw [← List.map_append]
    exact safe _ _
  exact attach (safe _ _) (safe _ _) (cohort _ _ _ r.tz) (fun _ _ _ _ => le_rfl)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
