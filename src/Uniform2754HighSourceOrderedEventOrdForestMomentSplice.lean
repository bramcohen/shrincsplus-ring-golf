import Uniform2754HighSourceOrderedEventOrdForestMomentGeo

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def fee : ℝ := 10000000021/10000000000

theorem fee_one : 1 ≤ fee := by norm_num [fee]

def splice (f : ℕ → ℝ) (g : Fin 15 → ℝ) (t : ℕ) :=
  if ht : 31 ≤ t ∧ t ≤ 45 then g ⟨t-31,by omega⟩ else f t

theorem early (f : ℕ → ℝ) (g : Fin 15 → ℝ) {t : ℕ} (ht : t ≤ 30) :
    splice f g t = f t := dif_neg (by omega)

theorem arrival (f : ℕ → ℝ) (g : Fin 15 → ℝ) (i : Fin 15) :
    splice f g (i.val+31) = g i := by
  unfold splice
  rw [dif_pos (by omega)]
  rfl

theorem lower {f : ℕ → ℝ} {g : Fin 15 → ℝ} {x : ℝ}
    (hf : ∀ t, x ≤ f t) (hg : ∀ i, x ≤ g i) (t : ℕ) : x ≤ splice f g t := by
  unfold splice
  split
  · exact hg _
  · exact hf _

def rate (i : Fin 15) : ℝ := ((row i).u:ℝ) / lam i.succ
def alpha (i : Fin 15) : ℝ := ((row i).v:ℝ) / K i.succ

theorem run_one (i : Fin 15) : (1:ℝ) ≤ lam i.succ := by
  exact_mod_cast (bounds i).2.2.2.2.2.2
theorem price_one (i : Fin 15) : (1:ℝ) ≤ K i.succ := by
  exact_mod_cast (bounds i).2.2.2.2.1

theorem rate_nonneg (i : Fin 15) : 0 ≤ rate i :=
  div_nonneg (by exact_mod_cast (bounds i).1) (zero_le_one.trans (run_one i))

theorem alpha_nonneg (i : Fin 15) : 0 ≤ alpha i :=
  div_nonneg (by exact_mod_cast (bounds i).2.2.1) (zero_le_one.trans (price_one i))

variable (d : Schedule)
def auxSchedule : Schedule :=
  { d with w := splice d.w rate, hw := lower d.hw rate_nonneg }

def extend : Chain where
  d := auxSchedule d
  run := splice (fun _ => d.lam) (fun i => lam i.succ)
  site := splice (fun t => max 1 (d.kap t)) (fun i => K i.succ)
  hit := splice (fun _ => d.xi) (fun i => K i.succ)
  factor := splice (fun _ => 1) alpha
  gamma := splice d.gamma (fun _ => fee)
  hrun := lower (fun _ => d.hlam) run_one
  hsite := lower (fun _ => le_max_left _ _) price_one
  hhit := lower (fun _ => d.hxi) price_one
  hfactor := lower (fun _ => zero_le_one) alpha_nonneg
  hgamma := lower d.gamma_one (fun _ => fee_one)

theorem norm_bound (hc : d.normalizer 32 9 ≤ 103935/100000) :
    (extend d).normalizer 36 9 ≤ 103936/100000 := by
  have hpre : d.normalizer 21 9 ≤ d.normalizer 32 9 := by
    unfold Schedule.normalizer
    rw [show 32 = 21+11 by decide,prod_range_add]
    exact le_mul_of_one_le_right (d.normalizer_nonneg 21 9)
      (one_le_prod fun i _ => d.gamma_one _)
  have e : (extend d).normalizer 36 9 = d.normalizer 21 9 * fee^15 := by
    unfold Chain.normalizer Schedule.normalizer
    rw [show 36 = 21+15 by decide,prod_range_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply prod_congr rfl
      intro i hi
      exact early d.gamma (fun _ => fee) (t:=9+i+1) (by have := mem_range.mp hi; omega)
    · rw [show fee^15 = ∏ _ ∈ range 15, fee by rw [prod_const,card_range]]
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show 9+(21+i)+1 = i+31 by omega]
      exact arrival d.gamma (fun _ => fee) ⟨i,this⟩
  rw [e]
  exact (mul_le_mul_of_nonneg_right (hpre.trans hc)
    (pow_nonneg (zero_le_one.trans fee_one) 15)).trans (by norm_num [fee])

#print axioms norm_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
