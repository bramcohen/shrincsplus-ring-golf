import Uniform2754HighSourceOrderedEventOrdWordGas
import Uniform2754HighSourceOrderedEventOrdWordTen
import Uniform2754HighSourceOrderedEventOrdWordRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
noncomputable section
set_option maxHeartbeats 1600000
open RunChain Finset ForestMass

theorem normalizer_rest (d : Schedule)
    (step : ∀ i : Fin 31, d.gamma (i.val+11) ≤ (limit (i.val+11) : ℝ) / G) :
    d.normalizer 31 10 ≤ 1037172 / 1000000 := by
  have aux (n : ℕ) (hn : n ≤ 31) :
      d.normalizer n 10 ≤ (product n : ℝ) / (G : ℝ)^n := by
    induction n with
    | zero => simp [Schedule.normalizer,product]
    | succ n ih =>
      rw [Schedule.normalizer,prod_range_succ,product,Nat.cast_mul,pow_succ,
        ← div_mul_div_comm]
      have v := step ⟨n,hn⟩
      change d.gamma (n+11) ≤ (limit (n+11) : ℝ) / G at v
      rw [show 10+n+1 = n+11 by omega,show 11+n = n+11 by omega]
      exact mul_le_mul (ih (by omega)) v (zero_le_one.trans (d.gamma_one _)) (by positivity)
  refine (aux 31 le_rfl).trans ?_
  rw [div_le_div_iff₀ (by norm_num [G]) (by norm_num)]
  exact_mod_cast product_bound

theorem normalizer_le (d : Schedule)
    (first : d.gamma 10 ≤ 1)
    (step : ∀ i : Fin 31, d.gamma (i.val+11) ≤ (limit (i.val+11) : ℝ) / G) :
    d.normalizer 32 9 ≤ 1037172 / 1000000 := by
  rw [show 32 = 31+1 by rfl,d.normalizer_succ]
  simpa only [one_mul] using
    mul_le_mul first (normalizer_rest d step) (d.normalizer_nonneg _ _) zero_le_one


variable (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))

include hp in
theorem relative_root_pair {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ 46) (z : Site)
    (hz : z ∈ kids (fullRoots path w (t-1))) :
    cc z - cc (path t) ∈ Date.pair (2*parentCC w t-2) := by
  obtain ⟨x,hx,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos (by omega),mem_singleton] at hx
  subst x
  rw [show cc (step (rt path w (t-1-1)) j) - cc (path t) = -2 * off path t (step (rt path w (t-1-1)) j)
    from by unfold cc off; ring]
  have hs := off_step path w hp (t-1) (rt path w (t-1-1)) j
  rw [Nat.sub_add_cancel (by omega),off_rt path w hp (by omega)] at hs
  rw [hs,Forest.kidsd,parentCC,Date.pair,mem_insert,mem_singleton]
  cases j
  · right; simp only [Bool.toNat_false,Nat.cast_zero]; ring
  · left; simp only [Bool.toNat_true,Nat.cast_one]; ring

include hp in
theorem full_normalizer {u : Data} {p : Forest.FPar}
    (hrate : Rates u p) (ok : Valid u) (hkRate : ∀ t, u.kap t = WordDP.price t)
    (d : Schedule) (xi : d.xi = 6)
    (rate : ∀ i : Fin 32, d.lam * d.w (i.val+10) = (gasU : ℝ))
    (price : ∀ i : Fin 32, d.kap (i.val+10) = (kapF i : ℝ))
    (partner : ∀ i : Fin 32, d.B (i.val+10) = 1+Forest.bb p (i.val+10))
    (orphan : ∀ i : Fin 32, d.orph (i.val+10) =
      fun z => Forest.orph p w (i.val+10) (off path (i.val+10) z))
    (root : ∀ i : Fin 32, d.rootKid (i.val+10) ⊆ kids (fullRoots path w (i.val+10-1)))
    (region : ∀ i : Fin 32, ∀ y ∈ d.region (i.val+10),
      y - cc (path (i.val+10)) ∈ window (winCC w (i.val+10)+1023) 4) :
    d.normalizer 32 9 ≤ 1037172/1000000 := by
  apply normalizer_le d
  · have ho := orphan ⟨0,by decide⟩
    change d.orph 10 = _ at ho
    rw [Schedule.gamma,ho]
    exact (gas_ten w p path hp _ _ _ _ _ _ (root ⟨0,by decide⟩)).le
  intro i
  let t := i.val+11
  have hlo : 11 ≤ t := by unfold t; omega
  have hhi : t ≤ 41 := by unfold t; omega
  have hk : (kapF i.succ : ℝ) = (units (u.kap t) : ℝ) := by
    rw [hkRate]
    unfold units kapF G
    push_cast
    norm_num
    rfl
  have hg := gasGam_all w hrate ok (t:=t) (by omega) (by omega) (u.kap t)
    (cc (path t)) (off path t) (d.rootKid t) (d.region t)
    (fun z => by unfold cc off; ring)
    (fun z hz => relative_root_pair w path hp (by omega) (by omega) z (root i.succ hz))
    (region i.succ)
  have hb := ok.gamma hlo hhi (w (t-2)) (w (t-1)) (w t)
  have h₁ : d.lam * d.w t = (gasU : ℝ) := rate i.succ
  have h₂ : d.kap t = (kapF i.succ : ℝ) := price i.succ
  have h₃ : d.B t = 1+Forest.bb p t := partner i.succ
  have h₄ : d.orph t = fun z => Forest.orph p w t (off path t z) := orphan i.succ
  change d.gamma t ≤ (limit t : ℝ) / G
  rw [Schedule.gamma,h₁,xi,h₂,h₃,h₄,hk]
  exact hg.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _))

#print axioms full_normalizer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
