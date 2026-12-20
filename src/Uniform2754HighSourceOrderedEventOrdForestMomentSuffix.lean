import Uniform2754HighSourceOrderedEventOrdForestMomentPrefix
import Uniform2754HighSourceOrderedEventOrdForestMomentArrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

variable (d : Schedule)

structure Data : Prop extends Main d where
  weight : ∀ i : Fin 32, d.lam * d.w (i.val+10) = (gasU:ℝ)
  region : ∀ t, 10 ≤ t → t ≤ 45 → d.region t = zone h path t
  partner : ∀ t, 10 ≤ t → t ≤ 45 → d.B t = 1+(rowB param t:ℝ)
  orphan : ∀ t, 10 ≤ t → t ≤ 45 → d.orph t = absolute h path t
  root : ∀ t, 10 ≤ t → t ≤ 45 → d.rootKid t ⊆ kids (fullRoots path b (t-1))

variable {h path d} (a : Data h path d)
include hp a

theorem Data.normalizer : (extend d).normalizer 36 9 ≤ 103936/100000 := by
  apply norm_bound
  refine (full_normalizer h d path hp a.hit a.weight a.price ?_ ?_ ?_ ?_).trans ?_
  · intro i
    rw [a.partner _ (by omega) (by omega),rowB_eq param (by omega)]
  · intro i
    rw [a.orphan _ (by omega) (by omega)]
    funext z
    exact background_eq param path b hp (t:=i.val+10) (by omega) z
  · exact fun i => a.root _ (by omega) (by omega)
  · intro i
    rw [a.region _ (by omega) (by omega)]
    exact shift_zone h path hp (by omega)
  · cases h <;> norm_num [fullCap]

theorem Data.suffix (i : Fin 15) (S : Slice) (l : List ℕ) (hl : runsOf S = some l) :
    (extend d).Step (i.val+30) S l := by
  have hR := a.root (i.val+31) (by omega) (by omega)
  have hw : (lam i.succ:ℝ) * rate i = (row i).u := by
    exact mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (run_one i)))
  have hk : (K i.succ:ℝ) * alpha i = (row i).v := by
    exact mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (price_one i)))
  have he : (extend d).activity (i.val+31) S =
      siteAct (row i).v (1+(rowB param (i.val+31):ℝ)) (absolute h path (i.val+31))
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
    exact empty_bound h path hp i hR
  have hpot := a.toMain.dominates i S l
  rw [a.region _ (by omega) (by omega)] at hpot
  refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans ((extend d).terminal _ S l)) fee_one)
  refine le_trans ?_ hpot
  exact moment_active i (center h path (i.val+30)) (center h path (i.val+31))
    (moment_background h path hp i) ((image_mono cc hR).trans (root_image h path (s:=i.val+30) (by omega) (by omega)))
    (alignment h path hp (s:=i.val+30) (by omega)) hl hn

theorem Data.mass (roots : ℕ → Slice) (N : ℕ) :
    ∑ Q ∈ middle roots N 36, (extend d).mass (readDay Q) 36 9 ∅ ≤ 3936/100000 := by
  refine ((extend d).middle_le roots N (a.toMain.prefix le_rfl (by decide)
    ∅ [] runsOf_empty (fun _ => rfl)) ?_).trans ?_
  swap
  · have hc := a.normalizer hp
    linarith
  intro s hlo hhi S l hl
  by_cases hs : s < 30
  · exact a.toMain.prefix hlo.le hs S l hl (by omega)
  obtain ⟨i,rfl⟩ : ∃ i : Fin 15, s = i.val+30 := ⟨⟨s-30,by omega⟩,by simp; omega⟩
  exact a.suffix hp i S l hl

#print axioms Data.mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
