import RootEarlyJoin
namespace Short2755.Primary.RootGame
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both pooled kept room)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable {w : Row} {x : J → I → ℚ}

theorem smallMean (w : Row) (hw : w ∈ tightTable) : RootInactive.room w ≤ 1/2 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem reduced {q : ℕ} (a : Trial I q) (hw : w ∈ tightTable)
    (law : Counts a.tape.toLaw w x) (hn : ∀ j i, 0 ≤ x j i)
    {plan : Ledger.Combined.Plan} {z : ℚ} (hz : 0 ≤ z) (num : bounded w plan z)
    (b : I → ℚ)
    (cover : ∀ i, (a.earlyScore i)^2 * scale^2 ≤ (sumAt x i)^2 + b i)
    (joint : pairs a.tape.toLaw x ≤ (1+1/10^6)*(a.tape.ev (sumAt x))^2)
    (rest : both w spill + 251/1000 + a.tape.ev b ≤
      694/1000*(w.second*scale^2)) :
    a.tape.ev (fun i => (a.earlyScore i)^2) ≤ w.second := by
  have hm := (add_le_add (add_le_add (Ledger.Combined.compare w plan).1
    (RootInactive.cut w hw id (fun _ _ _ => le_rfl))) le_rfl).trans num.1
  have h : a.tape.ev (sumAt x) ≤ 1/2 := (law id rfl (fun _ h => h)).trans
    (((le_add_of_nonneg_right hz).trans hm).trans (smallMean w hw))
  have h0 : 0 ≤ a.tape.ev (sumAt x) := sum_nonneg fun i _ =>
    mul_nonneg (a.tape.pos i) (sum_nonneg fun j _ => hn j i)
  apply earlyFromPool a hw law hn hz num b cover
  nlinarith only [rest,joint,pow_le_pow_left₀ h0 h 2]
#print axioms reduced
end
end Short2755.Primary.RootGame
