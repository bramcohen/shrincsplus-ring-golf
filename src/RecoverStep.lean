import Recover
namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open _root_.Short2755.Primary.Grid.Join.Measure
open Gain
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
variable {w : Row} {x : J → I → ℚ}

theorem improve {q : ℕ} {a : Trial I q} {p z : ℚ}
    {L : Distinct.Layout J K} {other b : I → ℚ}
    (hw : w ∈ tightTable) (hz : 0 ≤ z)
    (num : both w id + z ≤ RootInactive.room w)
    (pay : both w price + z ≤ cap w)
    (t : Inputs L a p w z x other b) :
    a.tape.ev (fun i => (a.earlyScore i)^2) ≤ (adjust w).second := by
  have law := t.law
  have hp := law price (by simp [price,clip,min_eq_left (show (0:ℚ) ≤ 2*d .equal by decide +kernel)])
    (fun v _ => add_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (div_nonneg (sq_nonneg _) (by have := (repricing .equal).1; positivity)))
  have hs := law spill (by simp [spill]) (fun v hv => mul_nonneg hv (le_max_left _ _))
  have h := mono a.tape.toLaw (f:=fun i => ∑ j, (x j i)^2)
    (g:=fun i => (cutoff+2)*(∑ j, price (x j i)) + ∑ j, spill (x j i)) (by
      intro i
      rw [mul_sum,←sum_add_distrib]
      exact sum_le_sum fun j _ => byPrice _ (t.nn j i))
  rw [add,mul,interchange] at h
  have diag := h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hp.trans ((le_add_of_nonneg_right hz).trans pay)) (by unfold cutoff; positivity)) hs)
  have u : a.tape.ev (sumAt x) ≤ 1/2 := (law id rfl (fun _ h => h)).trans
    (((le_add_of_nonneg_right hz).trans num).trans (smallMean w hw))
  have u0 : 0 ≤ a.tape.ev (sumAt x) := sum_nonneg fun i _ =>
    mul_nonneg (a.tape.pos i) (sum_nonneg fun j _ => t.nn j i)
  have pair : pairs a.tape.toLaw x ≤ 251/1000 := by
    linarith only [t.raw.bound hw,pow_le_pow_left₀ u0 u 2]
  have r := mono a.tape.toLaw t.comparison
  simp only [fun i => mul_comm ((a.earlyScore i)^2) (scale^2),add,mul] at r
  rw [square] at r
  unfold diagonal at r
  apply le_of_mul_le_mul_left _ (show 0 < scale^2 by have := scale_pos; positivity)
  linarith only [diag,r,t.remainder,pair,(numbers w hw).1]

theorem step {q : ℕ} {a : Trial I q} {p : ℚ}
    {r : Raw} (hw : w ∈ tightTable) (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    (h : Link a p w r) (bd : Flex.Bounds w r)
    (hp : Flex.payAll r ≤ cap w)
    (early : a.tape.ev (fun i => (a.earlyScore i)^2) ≤ (adjust w).second) :
    p ≤ q*(aim/2^127) := by
  have ok := checked .equal w hw
  have mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal w) .equal - Flex.budget w + effective w)/2^127 := by
    by_cases hc : w.cap = 1024
    · have e : w = tightG := by
        simp [tightTable] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exfalso; revert hc; decide +kernel
      subst w
      exact centeredG a.tape h.moment bd hp
    have eq : effective w = cap w := by simp [effective,cap,hc]
    rw [eq]
    exact (meanBound _ _ _ _ h.moment _ (Flex.ready hw bd)).trans (Flex.saved hw bd hp)
  obtain ⟨_,_,nn,small,ar,wk,co,oa⟩ := numbers w hw
  let v := rate w (effective w)
  have st : a.tape.cost q ≤ q*v := by
    apply strongAt a.tape ok.1 lo _ nn small ar
    unfold Gain.hazard
    rw [sub_add_cancel]
    exact mean
  have hm : a.tape.ev (main a) ≤ tier*(q*v)+2/2^160 := by
    have weak := mul_le_mul_of_nonneg_left a.weakMean (Nat.cast_nonneg q)
    have b := mul_le_mul_of_nonneg_left wk (Nat.cast_nonneg q : 0 ≤ (q:ℚ))
    unfold main
    rw [add,add,mul,mul]
    unfold Tape.cost at st
    unfold tier
    linarith only [st,weak,b,a.deadMean]
  have he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*early131 (adjust w) :=
    a.count.bound oa _ early lo hi
  obtain ⟨y,f,out,residual,hf,hu,hr,ho,hs⟩ := h.reduction
  rw [quotient] at hu
  apply (viaRectangle y f hf hu (hr.trans ((mono a.tape.toLaw ho).trans
    (average a (w:=w) hs)))).trans
  calc
    _ ≤ Primary.allowance*(q*costAt w v) :=
      mul_le_mul_of_nonneg_left (composeAt ok.1 lo hm he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*costAt w v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)
#print axioms improve
#print axioms step
end
end Short2755.Primary.RootGame.Recover
