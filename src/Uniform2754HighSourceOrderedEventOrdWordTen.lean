import Uniform2754HighSourceOrderedEventOrdWordSupport
import Uniform2754HighSourceOrderedEventOrdForestSchedule

/-! Before the prefix arc contains two adjacent chain sites, the
empty-input gas has only its empty term. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable (w : ℕ → Bool) (p : Forest.FPar) (path : ℕ → Site)

theorem orphan_reach (x : Forest.Off) (h : Forest.orph p w 10 x ≠ 0) : Reach w 10 x := by
  rw [orph_formula w p (by decide),arriving] at h
  by_cases h0 : total w p 9 (Forest.par0 w 10 x) = 0
  · apply reach_parent1 w 9
    apply total_reach w p (by decide)
    intro h1
    exact h (by rw [h0,h1,add_zero,mul_zero])
  exact reach_parent0 w 9 x (total_reach w p (by decide) _ h0)

theorem separated (x y : Site) (hx : Reach w 10 (off path 10 x))
    (hy : Reach w 10 (off path 10 y)) : cc x + 1 ≠ cc y := by
  intro h
  apply separate w (by decide) hx hy
  have he : ∀ z : Site, (1024:Forest.Off)*cc z = zc z := by
    intro z
    rw [cc,← mul_assoc,show (1024:Forest.Off)*(-2) = 1 by decide,one_mul]
  have e := congrArg (fun v : Forest.Off => 1024*v) h
  simp only [mul_add,mul_one,he] at e
  unfold off
  rw [← e]
  ring

theorem gas_ten (hp : ∀ t, path (t+1) = step (path t) (w t))
    (u xi kap B : ℝ) (R : Finset Site) (A : Finset Forest.Off)
    (hr : R ⊆ kids (fullRoots path w 9)) :
    gasGam u xi kap B (fun x => Forest.orph p w 10 (off path 10 x)) R A nxtRS = 1 := by
  let a := siteAct kap B (fun x => Forest.orph p w 10 (off path 10 x)) R ∅
  have hrch (x : Site) (hx : a x ≠ 0) : Reach w 10 (off path 10 x) := by
    by_cases hk : x ∈ R
    · obtain ⟨y,hy,b,rfl⟩ := (mem_kids _ _).mp (hr hk)
      have h := (mem_full path w hp (by decide) (by decide) y).mp hy
      rw [show 10 = 9+1 by rfl,off_step path w hp,h]
      exact reach_kid w (reach_root w (by decide)) b
    apply orphan_reach w p
    intro he
    exact hx (by simp [a,siteAct,he,hk,kids])
  unfold gasGam gasZ
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [nxtRS_empty]
    exact gasWt_empty _ _ _ _
  intro S _ hS
  cases hn : nxtRS S with
  | none => rfl
  | some l =>
    have hf : ¬ IsFull S := by
      intro h
      simp [nxtRS,runsOf_of_full h] at hn
    have hadj := ((nxtRS_eq_some_iff_sites hf).mp hn).2
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hS
    have hz : ∃ z ∈ S, a z = 0 := by
      by_contra! h
      rcases hadj _ (mem_image_of_mem cc hx) with hl|hr
      · obtain ⟨y,hy,he⟩ := mem_image.mp hl
        exact separated w path y x (hrch y (h y hy)) (hrch x (h x hx)) (by rw [he,sub_add_cancel])
      · obtain ⟨y,hy,he⟩ := mem_image.mp hr
        exact separated w path x y (hrch x (h x hx)) (hrch y (h y hy)) he.symm
    obtain ⟨z,hz,h0⟩ := hz
    simp only [gasWt]
    rw [prod_eq_zero hz h0,mul_zero,zero_mul]

#print axioms gas_ten
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
