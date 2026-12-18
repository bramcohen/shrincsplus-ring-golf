import SeventeenImprove
namespace Short2755.Primary.RootGame.Net
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
variable {w : Row} {x : J → I → ℚ} {q : ℕ} {a : Trial I q} {p z : ℚ}
    {L : Distinct.Layout J K} {other b : I → ℚ}

-- The price and the high-load allowance share a linear term in the
-- expectation. No pointwise discount of the output event is needed.
theorem minimal (hw : w ∈ tightTable) (hz : 0 ≤ z)
    (num : both w id + z ≤ RootInactive.room w)
    (light : a.light = sumAt (litAt x)) (extra : a.extra = paidAt x z other)
    (nn : ∀ j i, 0 ≤ x j i) (law : Counts a.tape.toLaw w x)
    (cover0 : ∀ i, a.tape.mx i ≤ max Alt131.c (a.light i) + a.extra i)
    (clipped : Distinct.Fits L a.tape.toLaw w (litAt x))
    (fee saving : ℚ) (pos : 0 ≤ saving)
    (pay : both w price + z ≤ fee + saving)
    (high : a.tape.ev other + saving/2^127 ≤ acc*Cap.U w + Cap.F w) :
    a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal w) .equal - Flex.budget w + fee)/2^127 := by
  let u := fun i => other i + saving/2^127
  have hu : a.tape.ev u ≤ acc*Cap.U w + Cap.F w := by
    unfold u
    rw [add,const]
    exact high
  have shift (i : I) : paidAt x z u i = paidAt x z other i + saving/2^127 := by
    unfold paidAt u
    simp only [add_assoc]
  have cover := cover0
  rw [light,extra] at cover
  have aug (i : I) : a.tape.mx i ≤ max Alt131.c (sumAt (litAt x) i) + paidAt x z u i := by
    rw [shift]
    exact (cover i).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  have h := pooledMoments a.tape w x z hz u nn law aug (clipped.bound hw) hu
  let r := pooled w z
  let m := (Flex.t w).m
  have hd := (repricing .equal).1
  have hpD : 0 < D .equal := by unfold D; positivity
  have upper : (r.norm 0).m ≤ m := by
    change acc*((both w id + z)/scale)*2^127 ≤ m
    rw [normalized,div_mul_cancel₀ _ (by norm_num)]
    exact num.trans (le_max_left _ _)
  have ha : 0 < acc := by decide +kernel
  have lower : 0 ≤ (r.norm 0).m := mul_nonneg (mul_nonneg ha.le h.positive) (by positivity)
  have heavy : 0 ≤ (r.norm 0).h := by
    change 0 ≤ acc*((both w RootInactive.heavy + z)/scale)*2^127
    rw [normalized,div_mul_cancel₀ _ (by norm_num)]
    exact add_nonneg (RootInactive.nn _ fun _ _ => sub_nonneg.mpr (min_le_left _ _)) hz
  have hm : a.tape.ev (sumAt (litAt x)) ≤ m / 2^127 := by
    apply h.first.trans
    rw [le_div_iff₀ (by norm_num : (0:ℚ)<2^127),mul_sub,sub_mul]
    exact (sub_le_self _ heavy).trans upper
  have hs := majorize a.tape.toLaw a.tape.mx _ _ Alt131.c (D .equal) _ hpD hm cover
  have e : a.tape.ev (paidAt x z u) = a.tape.ev (paidAt x z other) + saving/2^127 := by
    simp_rw [show paidAt x z u = (fun i => paidAt x z other i + saving/2^127) from funext shift,
      RootGame.add,RootGame.const]
  have main : a.tape.ev a.tape.mx ≤ Alt131.c +
      (scatter r + (m / 2^127 - Alt131.c + D .equal)^2)/(4*D .equal) +
      extras r - saving/2^127 := by
    apply hs.trans
    have ss := h.second
    rw [e] at ss
    change _ ≤ scatter r + 4*D .equal*extras r at ss
    field_simp
    linarith only [ss]
  have identity : Alt131.c +
      (scatter r + (m / 2^127 - Alt131.c + D .equal)^2)/(4*D .equal) +
      extras r - saving/2^127 =
      Alt131.c + (Flex.payAll r + ((r.norm 0).m^2/10^6 + Flex.shift w ^ 2)/(4*d .equal)
        + (r.norm 0).u + (r.norm 0).f - saving)/2^127 := by
    unfold scatter extras Flex.payAll Shared.payAll Flex.shift base m
    simp only [Raw.norm,D]
    field_simp
    ring
  rw [identity] at main
  apply main.trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  have price' : Flex.payAll r ≤ fee + saving := by
    simp only [r,Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay
  have u' : (r.norm 0).u ≤ (Flex.t w).u := (Cap.table w hw).2.1
  have f' : (r.norm 0).f ≤ (Flex.t w).f := (Cap.table w hw).2.2.2.le
  have corr := div_le_div_of_nonneg_right (add_le_add_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ lower upper 2) (by norm_num : (0:ℚ) ≤ 10^6))
    (Flex.shift w ^ 2)) (by positivity : 0 ≤ 4*d .equal)
  have hc := (Flex.caps w hw).2.2.2
  unfold Shared.t at hc
  unfold m at corr
  linarith only [price',u',f',corr,hc]
theorem direct (hw : w ∈ tightTable) (hz : 0 ≤ z)
    (num : both w id + z ≤ RootInactive.room w)
    (t : Inputs L a p w z x other b)
    (fee saving : ℚ) (pos : 0 ≤ saving)
    (pay : both w price + z ≤ fee + saving)
    (high : a.tape.ev other + saving/2^127 ≤ acc*Cap.U w + Cap.F w) :
    a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal w) .equal - Flex.budget w + fee)/2^127 := by
  exact minimal hw hz num t.light t.extra t.nn t.law t.cover t.clipped fee saving pos pay high
#print axioms minimal
#print axioms direct
end
end Short2755.Primary.RootGame.Net
