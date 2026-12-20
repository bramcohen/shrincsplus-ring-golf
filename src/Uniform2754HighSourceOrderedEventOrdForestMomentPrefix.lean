import Uniform2754HighSourceOrderedEventOrdForestMomentSplice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (d : Schedule)

structure Main : Prop where
  run : d.lam = 6
  hit : d.xi = 6
  price : ∀ i : Fin 32, d.kap (i.val+10) = (kapF i : ℝ)
  steps : ∀ s, 10 ≤ s → s < 30 → d.Step s

variable {d} (m : Main d)
include m

theorem Main.kap {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 30) : 1 ≤ d.kap t := by
  obtain ⟨i,rfl⟩ : ∃ i : Fin 32, t = i.val+10 := ⟨⟨t-10,by omega⟩,by simp; omega⟩
  rw [m.price]
  exact_mod_cast kapF_ge_one i

theorem Main.prefix {s : ℕ} (lo : 9 ≤ s) (hi : s < 30) (S : Slice) (l : List ℕ)
    (hl : runsOf S = some l) (h0 : s = 9 → S = ∅) : (extend d).Step s S l := by
  have ht : s+1 ≤ 30 := by omega
  simp only [Chain.Step,Chain.activity,Chain.potential,extend,auxSchedule,early _ _ ht,
    early _ _ hi.le,max_eq_right (m.kap (by omega) ht),mul_one]
  by_cases he : s = 9
  · specialize h0 he
    subst S
    rw [runsOf_empty] at hl
    cases hl
    rw [slicePot_empty,mul_one]
    exact le_rfl
  rw [max_eq_right (m.kap (by omega) hi.le)]
  exact m.steps s (by omega) hi S l hl

theorem Main.source (i : Fin 15) :
    (lam i.castSucc:ℝ) ≤ (extend d).run (i.val+30) ∧
    (K i.castSucc:ℝ) ≤ (extend d).site (i.val+30) ∧
    (K i.castSucc:ℝ) ≤ (extend d).hit (i.val+30) := by
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    subst i
    have hp : d.kap 30 = (kapF 20:ℝ) := m.price 20
    change (lam 0:ℝ) ≤ (extend d).run 30 ∧ (K 0:ℝ) ≤ (extend d).site 30 ∧
      (K 0:ℝ) ≤ (extend d).hit 30
    simp only [extend,early _ _ (le_refl 30),hp,m.run,m.hit]
    exact ⟨by exact_mod_cast entry.2.2, le_max_of_le_right (by exact_mod_cast entry.1),
      by exact_mod_cast entry.2.1⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin 15, i.val = j.val+1 := ⟨⟨i.val-1,by omega⟩,by simp; omega⟩
  have he : i.castSucc = j.succ := Fin.ext hj
  rw [he,show i.val+30=j.val+31 by omega]
  simp only [extend,arrival,le_refl,and_self]

theorem Main.dominates (i : Fin 15) (S : Slice) (l : List ℕ) :
    slicePot (lam i.castSucc) (K i.castSucc) (K i.castSucc) S (d.region (i.val+30)) l ≤
      (extend d).potential (i.val+30) S l := by
  obtain ⟨hr,hs,hx⟩ := m.source i
  have hk : (0:ℝ) ≤ K i.castSucc := by unfold K; split <;> positivity
  have hL : (0:ℝ) ≤ lam i.castSucc := by
    have hn : 0 ≤ lam i.castSucc := by
      unfold lam K
      split_ifs <;> positivity
    exact_mod_cast hn
  unfold Chain.potential slicePot xiW
  rw [listPot_eq_pow,listPot_eq_pow]
  exact mul_le_mul (pow_le_pow_left₀ hk hx _)
    (mul_le_mul (pow_le_pow_left₀ hL hr _) (pow_le_pow_left₀ hk hs _)
      (pow_nonneg hk _) (pow_nonneg (hL.trans hr) _))
    (mul_nonneg (pow_nonneg hL _) (pow_nonneg hk _)) (pow_nonneg (hk.trans hx) _)

#print axioms Main.dominates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
