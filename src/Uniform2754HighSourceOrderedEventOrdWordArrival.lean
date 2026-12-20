import Uniform2754HighSourceOrderedEventOrdWordRaise
import Uniform2754HighSourceOrderedEventOrdWordGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
open ForestMoment (row bounds raise_hit)
open ForestMoment.Input (K)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (w : ℕ → Bool) (p : Forest.FPar) (path : ℕ → Site)
  (hp : ∀ s, path (s+1) = step (path s) (w s))
  {u : Data} (hrate : Rates u p) (ok : Valid u)

include hp hrate ok in
theorem empty_bound (i : Fin 15) {R : Slice}
    (hr : R ⊆ kids (fullRoots path w (i.val+30))) :
    gasGam (row i).u (K i.succ) (row i).v (1+(rowB p (i.val+31):ℝ))
      (absolute w p path (i.val+31)) R (zone w path (i.val+31)) nxtRS ≤ 10000000021/10000000000 := by
  obtain ⟨hu,hu',hv,hv',hk,hk',_⟩ := bounds i
  have h0 : (0:ℝ) ≤ (row i).u := by exact_mod_cast hu
  have h1 : ((row i).u : ℝ) ≤ 17256/100000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hu'
  have h2 : (0:ℝ) ≤ (row i).v := by exact_mod_cast hv
  have h3 : ((row i).v : ℝ) ≤ 3 := by exact_mod_cast hv'
  have h4 : (1:ℝ) ≤ K i.succ := by exact_mod_cast hk
  have h5 : (K i.succ : ℝ) ≤ 6 := by exact_mod_cast hk'
  have he : absolute w p path (i.val+31) = fun z => Forest.orph p w (i.val+31)
      (off path (i.val+31) z) := by
    funext z
    exact background_eq p path w hp (t:=i.val+31) (by omega) z
  rw [he,rowB_eq p (by omega)]
  have ho (z : Site) := (orphan_bounds w hrate ok (t:=i.val+31) (by omega) (by omega) (off path (i.val+31) z)).1
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums p (i.val+31)).2
  refine (raise_hit h0 (zero_le_one.trans h4) h5 (siteAct_nonneg h2 hb ho R ∅) _).trans ?_
  have core (t : ℕ) (ht : 31 ≤ t) (ht' : t ≤ 45) (hr' : R ⊆ kids (fullRoots path w (t-1))) :
      gasGam (row i).u 6 (row i).v (1+Forest.bb p t)
        (fun z => Forest.orph p w t (off path t z)) R (zone w path t) nxtRS ≤ 10000000021/10000000000 := by
    have hx (z : Site) : cc z - cc (path t) = -2*off path t z := by unfold cc off; ring
    have hp' := fun z hz => relative_root_pair w path hp (t:=t) (by omega) (by omega) z (hr' hz)
    have hw := shift_zone w path hp (t:=t) (by omega)
    have hg := gasGam_all w hrate ok (t:=t) (by omega) ht' (6*G) _ _ _ _ hx hp' hw
    have hk6 : (units (6*G) : ℝ) = 6 := by norm_num [units,G]
    rw [hk6] at hg
    have hv : (u.gamma t (6*G) (w (t-2)) (w (t-1)) (w t) : ℝ) ≤ 1000000002200 := by
      exact_mod_cast ok.tail ht ht' (w (t-2)) (w (t-1)) (w t)
    have hle := hg.trans (div_le_div_of_nonneg_right hv (Nat.cast_nonneg G))
    let o := fun z => Forest.orph p w t (off path t z)
    have hn (z : Site) : 0 ≤ o z := (orphan_bounds w hrate ok (by omega) ht' _).1
    have hB := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums p t).2
    have hh : 2 * gasGam (row i).u 6 (row i).v (1+Forest.bb p t) o R (zone w path t) nxtRS ≤
        1 + gasGam gasU 6 6 (1+Forest.bb p t) o R (zone w path t) nxtRS := by
      apply gas_half _ h0 (by norm_num [gasU]; linarith) (siteAct_nonneg h2 hB hn _ _)
      intro z
      have hm := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hn z) hB)
      unfold siteAct
      split_ifs <;> linarith
    unfold G at hle
    unfold o at hh
    linarith
  exact core _ (by omega) (by omega) hr

#print axioms empty_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
