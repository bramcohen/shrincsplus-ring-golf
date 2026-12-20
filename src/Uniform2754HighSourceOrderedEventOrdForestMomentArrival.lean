import Uniform2754HighSourceOrderedEventOrdForestMomentGeo

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem raise_hit {u k : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k) (hk' : k ≤ 6) {a : Site → ℝ}
    (ha : ∀ z, 0 ≤ a z) (A : Finset Coord) :
    gasZ u k a A nxtRS ≤ gasZ u 6 a A nxtRS := by
  apply sum_le_sum
  intro S _
  cases nxtRS S with
  | none => exact le_rfl
  | some l =>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hk' _)
      (mul_nonneg (pow_nonneg hu _) (prod_nonneg fun z _ => ha z))

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

include hp in
theorem empty_bound (i : Fin 15) {R : Slice}
    (hr : R ⊆ kids (fullRoots path b (i.val+30))) :
    gasGam (row i).u (K i.succ) (row i).v (1+(rowB param (i.val+31):ℝ))
      (absolute h path (i.val+31)) R (zone h path (i.val+31)) nxtRS ≤ 10000000021/10000000000 := by
  obtain ⟨hu,hu',hv,hv',hk,hk',_⟩ := bounds i
  have h0 : (0:ℝ) ≤ (row i).u := by exact_mod_cast hu
  have h1 : ((row i).u : ℝ) ≤ 17256/100000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hu'
  have h2 : (0:ℝ) ≤ (row i).v := by exact_mod_cast hv
  have h3 : ((row i).v : ℝ) ≤ 3 := by exact_mod_cast hv'
  have h4 : (1:ℝ) ≤ K i.succ := by exact_mod_cast hk
  have h5 : (K i.succ : ℝ) ≤ 6 := by exact_mod_cast hk'
  have he : absolute h path (i.val+31) = fun z => Forest.orph param b (i.val+31)
      (off path (i.val+31) z) := by
    funext z
    exact background_eq param path b hp (t:=i.val+31) (by omega) z
  rw [he,rowB_eq param (by omega)]
  have ho (z : Site) := (carry_bounds h i (off path (i.val+31) z)).1
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums (i.val+31)).2
  refine (raise_hit h0 (zero_le_one.trans h4) h5 (siteAct_nonneg h2 hb ho R ∅) _).trans ?_
  have core (t : ℕ) (ht : 31 ≤ t) (ht' : t ≤ 45) (hr' : R ⊆ kids (fullRoots path b (t-1))) :
      gasGam (row i).u 6 (row i).v (1+Forest.bb param t)
        (fun z => Forest.orph param b t (off path t z)) R (zone h path t) nxtRS ≤ 10000000021/10000000000 := by
    have hx (z : Site) : cc z - cc (path t) = -2*off path t z := by unfold cc off; ring
    have hp' := fun z hz => relative_root_pair h path hp (t:=t) (by omega) (by omega) z (hr' hz)
    have hw := shift_zone h path hp (t:=t) (by omega)
    by_cases he : t ≤ 41
    · obtain ⟨j,rfl⟩ : ∃ j : Fin 11, t = j.val+31 := ⟨⟨t-31,by omega⟩,by simp; omega⟩
      exact mid_empty_gas h j _ _ _ _ hx hp' hw h0 h1 h2 h3
    · obtain ⟨j,rfl⟩ : ∃ j : Fin 4, t = j.val+42 := ⟨⟨t-42,by omega⟩,by simp; omega⟩
      exact tail_empty_gas h j _ _ _ _ hx hp' hw h0 h1 h2 h3
  exact core _ (by omega) (by omega) hr

#print axioms empty_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
