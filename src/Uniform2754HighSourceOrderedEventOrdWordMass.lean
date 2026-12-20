import Uniform2754HighSourceOrderedEventOrdWordArrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass ForestMoment
open ForestMoment.Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (w : ℕ → Bool) (path : ℕ → Site)
    (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) (w s))
    (p : Forest.FPar) (rateOK : RatesOK p.q (rowR p.u p.z) (Frow (ForestMass.weight p)))
    {u : WordDP.Data} (hrate : Rates u p) (ok : Valid u) (hkRate : ∀ t, u.kap t = price t)


theorem narrow_norm (d₀ : Schedule) (hc : d₀.normalizer 32 9 ≤ 1037172/1000000) :
    (extend d₀).normalizer 36 9 ≤ 1037173/1000000 := by
  have hpre : d₀.normalizer 21 9 ≤ d₀.normalizer 32 9 := by
    unfold Schedule.normalizer
    rw [show 32 = 21+11 by decide,prod_range_add]
    exact le_mul_of_one_le_right (d₀.normalizer_nonneg 21 9)
      (one_le_prod fun i _ => d₀.gamma_one _)
  have e : (extend d₀).normalizer 36 9 = d₀.normalizer 21 9 * fee^15 := by
    unfold Chain.normalizer Schedule.normalizer
    rw [show 36 = 21+15 by decide,prod_range_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply prod_congr rfl
      intro i hi
      exact ForestMoment.early d₀.gamma (fun _ => fee) (t:=9+i+1) (by have := mem_range.mp hi; omega)
    · rw [show fee^15 = ∏ _ ∈ range 15, fee by rw [prod_const,card_range]]
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show 9+(21+i)+1 = i+31 by omega]
      exact arrival d₀.gamma (fun _ => fee) ⟨i,this⟩
  rw [e]
  exact (mul_le_mul_of_nonneg_right (hpre.trans hc)
    (pow_nonneg (zero_le_one.trans fee_one) 15)).trans (by norm_num [fee])



structure ScheduleInfo (d : Schedule) : Prop extends Main d where
  region : ∀ t, 10 ≤ t → t ≤ 45 → d.region t = WordDP.zone w path t
  partner : ∀ t, 10 ≤ t → t ≤ 45 → d.B t = 1+(rowB p t:ℝ)
  orphan : ∀ t, 10 ≤ t → t ≤ 45 → d.orph t = WordDP.absolute w p path t
  root : ∀ t, 10 ≤ t → t ≤ 45 → d.rootKid t ⊆ kids (fullRoots path w (t-1))
  norm : d.normalizer 32 9 ≤ 1037172/1000000

variable {d : Schedule} (a : ScheduleInfo w path p d)
include hp hrate ok a

theorem suffix (i : Fin 15) (S : Slice) (l : List ℕ) (hl : runsOf S = some l) :
    (extend d).Step (i.val+30) S l := by
  have hR := a.root (i.val+31) (by omega) (by omega)
  have hw : (lam i.succ:ℝ) * rate i = (row i).u := by
    exact mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (run_one i)))
  have hk : (K i.succ:ℝ) * alpha i = (row i).v := by
    exact mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (price_one i)))
  have he : (extend d).activity (i.val+31) S =
      siteAct (row i).v (1+(rowB p (i.val+31):ℝ)) (WordDP.absolute w p path (i.val+31))
        (d.rootKid (i.val+31)) S := by
    simp only [Chain.activity,extend,auxSchedule,arrival,hk,
      a.partner (i.val+31) (by omega) (by omega),a.orphan (i.val+31) (by omega) (by omega)]
  unfold Chain.Step
  rw [show i.val+30+1 = i.val+31 by omega,he]
  change gasZ ((extend d).run (i.val+31) * splice d.w rate (i.val+31))
    ((extend d).hit (i.val+31)) _ (d.region (i.val+31)) _ ≤ _
  rw [a.region _ (by omega) (by omega),arrival]
  have hr : (extend d).run (i.val+31) = (lam i.succ:ℝ) := by simp only [extend,arrival]
  have hh : (extend d).hit (i.val+31) = (K i.succ:ℝ) := by simp only [extend,arrival]
  have hg : (extend d).gamma (i.val+31) = fee := by simp only [extend,arrival]
  rw [hr,hh,hg,hw]
  rcases S.eq_empty_or_nonempty with rfl|hn
  · rw [runsOf_empty] at hl
    cases hl
    rw [Chain.potential,slicePot_empty,mul_one]
    exact WordDP.empty_bound w p path hp hrate ok i hR
  have hpot := a.toMain.dominates i S l
  rw [a.region _ (by omega) (by omega)] at hpot
  refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans ((extend d).terminal _ S l)) fee_one)
  refine le_trans ?_ hpot
  exact moment_active i (WordDP.center w path (i.val+30)) (WordDP.center w path (i.val+31))
    (WordDP.moment_background w p path hp hrate ok i) ((image_mono cc hR).trans (WordDP.root_image w path (s:=i.val+30) (by omega) (by omega)))
    (WordDP.alignment w path hp (s:=i.val+30) (by omega)) hl hn

theorem mass_of_info (roots : ℕ → Slice) (N : ℕ) :
    ∑ Q ∈ middle roots N 36, (extend d).mass (readDay Q) 36 9 ∅ ≤ 37173/1000000 := by
  refine ((extend d).middle_le roots N (a.toMain.prefix le_rfl (by decide)
    ∅ [] runsOf_empty (fun _ => rfl)) ?_).trans ?_
  swap
  · have hc := narrow_norm d a.norm
    linarith
  intro s hlo hhi S l hl
  by_cases hs : s < 30
  · exact a.toMain.prefix hlo.le hs S l hl (by omega)
  obtain ⟨i,rfl⟩ : ∃ i : Fin 15, s = i.val+30 := ⟨⟨s-30,by omega⟩,by simp; omega⟩
  exact suffix w path hp p hrate ok a i S l hl


omit a in
include hkRate in
theorem mass (m : Main (WordDP.base w path p rateOK)) (roots : ℕ → Slice) (N : ℕ) :
    ∑ Q ∈ middle roots N 36, (extend (WordDP.base w path p rateOK)).mass (readDay Q) 36 9 ∅ ≤
      37173/1000000 := by
  apply mass_of_info w path hp p hrate ok
  exact ⟨m,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => Subset.rfl,base_normalizer w path hp p rateOK hrate ok hkRate⟩

#print axioms mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
