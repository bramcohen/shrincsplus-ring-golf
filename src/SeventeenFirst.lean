import SeventeenImprove
import SmallMoment
namespace Short2755.Primary.RootGame.Seventeen
open Gain Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both pooled kept)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

theorem stepDirect {I : Type} [Fintype I] {q : ℕ} {a : Trial I q} {p : ℚ}
    {r : Raw} (lo : first.lo ≤ q) (hi : q ≤ first.hi)
    (aFM : FactorialCount a.tape.toLaw q) (same : a.count.n = aFM.n)
    (h : Link a p tightG r)
    (hsq : a.tape.ev (fun i => (a.earlyScore i)^2) ≤ first.second)
    (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal tightG) .equal - Flex.budget tightG + pool)/2^127) : p ≤ q*(1/2^127) := by
  obtain ⟨op,ht,_,nn,small,ar,wk,co⟩ := firstNumbers
  have st : a.tape.cost q ≤ q*v := by
    apply strongAt a.tape op lo _ nn small ar
    unfold risk Gain.hazard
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
  have he : a.tape.ev (terminalCost a.count.n tightG a.earlyScore) ≤ q*early131 first :=
    by
      rw [same]
      exact Small.momentAt first ⟨op,ht,le_rfl⟩ rfl rfl aFM _ hsq lo hi
  obtain ⟨y,f,out,residual,hf,hu,hr,ho,hs⟩ := h.reduction
  rw [quotient] at hu
  apply (viaRectangle y f hf hu (hr.trans ((mono a.tape.toLaw ho).trans
    (average a (w:=tightG) hs)))).trans
  calc
    _ ≤ Primary.allowance*(q*costAt) :=
      mul_le_mul_of_nonneg_left (composeAt op lo hm he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*costAt) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)

theorem step {I : Type} [Fintype I] {q : ℕ} {a : Trial I q} {p : ℚ}
    {r : Raw} (lo : first.lo ≤ q) (hi : q ≤ first.hi)
    (aFM : FactorialCount a.tape.toLaw q) (same : a.count.n = aFM.n)
    (h : Link a p tightG r) (bd : Flex.Bounds tightG r)
    (hsq : a.tape.ev (fun i => (a.earlyScore i)^2) ≤ first.second)
    (hp : Flex.payAll r ≤ pool) : p ≤ q*(1/2^127) := by
  have hw : tightG ∈ tightTable := by simp [tightTable]
  have ready := Flex.ready hw bd
  have mean := meanBound _ _ _ _ h.moment _ ready
  exact stepDirect lo hi aFM same h hsq (mean.trans (Flex.saved hw bd hp))

#print axioms step
end
end Short2755.Primary.RootGame.Seventeen
