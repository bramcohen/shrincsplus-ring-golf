import ReserveCap
namespace Short2755.Primary.RootGame.Reserve
open Gain Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both pooled kept)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

theorem stepDirect {I : Type} [Fintype I] {q : ℕ} {a : Trial I q} {p : ℚ} {w : Row}
    {r : Raw} (hw : w ∈ tightTable) (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    (h : Link a p w r)
    (amount : ℚ) (validAmount : 0 ≤ hazard w amount ∧ hazard w amount ≤ 1/2 ∧
      arg w amount ≤ 1 ∧ 3*Alt131.c ≤ 5*rate w amount ∧
      Primary.allowance*bill w (rate w amount) ≤ targetRate/2^127)
    (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal w) .equal - Flex.budget w + amount)/2^127) : p ≤ q*(targetRate/2^127) := by
  have ok := checked .equal w hw
  have calcRate : ∃ v : ℚ, a.tape.cost q ≤ q*v ∧ 3*Alt131.c ≤ 5*v ∧
      Primary.allowance * bill w v ≤ targetRate/2^127 := by
      obtain ⟨nn,small,ar,weak,final⟩ := validAmount
      refine ⟨rate w (amount),?_,weak,final⟩
      apply strongAt a.tape ok.1 lo _ nn small ar
      unfold Gain.hazard
      rw [sub_add_cancel]
      exact mean
  obtain ⟨v,st,wk,co⟩ := calcRate
  have hm : a.tape.ev (main a) ≤ tier*(q*v)+2/2^160 := by
    have weak := mul_le_mul_of_nonneg_left a.weakMean (Nat.cast_nonneg q)
    have b := mul_le_mul_of_nonneg_left wk (Nat.cast_nonneg q : 0 ≤ (q:ℚ))
    unfold main
    rw [add,add,mul,mul]
    unfold Tape.cost at st
    unfold tier
    linarith only [st,weak,b,a.deadMean]
  have he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*early131 (tune w) :=
    a.count.bound (tuned w hw) _ h.earlySecond lo hi
  obtain ⟨y,f,out,residual,hf,hu,hr,ho,hs⟩ := h.reduction
  rw [quotient] at hu
  apply (viaRectangle y f hf hu (hr.trans ((mono a.tape.toLaw ho).trans
    (average a (w:=w) hs)))).trans
  calc
    _ ≤ Primary.allowance*(q*bill w v) :=
      mul_le_mul_of_nonneg_left (composeAt ok.1 lo hm he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*bill w v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)

theorem stepAt {I : Type} [Fintype I] {q : ℕ} {a : Trial I q} {p : ℚ} {w : Row}
    {r : Raw} (hw : w ∈ tightTable) (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    (h : Link a p w r) (bd : Flex.Bounds w r)
    (amount : ℚ) (validAmount : 0 ≤ hazard w amount ∧ hazard w amount ≤ 1/2 ∧
      arg w amount ≤ 1 ∧ 3*Alt131.c ≤ 5*rate w amount ∧
      Primary.allowance*bill w (rate w amount) ≤ targetRate/2^127)
    (hp : Flex.payAll r ≤ amount) : p ≤ q*(targetRate/2^127) := by
  have ready := Flex.ready hw bd
  have mean := meanBound _ _ _ _ h.moment _ ready
  exact stepDirect hw lo hi h amount validAmount (mean.trans (Flex.saved hw bd hp))

theorem step {I : Type} [Fintype I] {q : ℕ} {a : Trial I q} {p : ℚ} {w : Row}
    {r : Raw} (hw : w ∈ tightTable) (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    (h : Link a p w r) (bd : Flex.Bounds w r)
    (hp : Flex.payAll r ≤ budget w) : p ≤ q*(targetRate/2^127) :=
  stepAt hw lo hi h bd (budget w) (valid w hw).2 hp

#print axioms step
end
end Short2755.Primary.RootGame.Reserve
