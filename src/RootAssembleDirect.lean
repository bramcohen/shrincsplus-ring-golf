import RootAssembleFinish
import RootActiveCertSavings
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open _root_.Short2755.Primary.Grid.Join.Measure
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three restThree priceAndMean savings)
noncomputable section
set_option maxHeartbeats 9500000
set_option maxRecDepth 18000

def direct (strict : Bool) (w : Row) (z : ℚ) : Prop :=
  both w id + z ≤ RootInactive.room w ∧ both w price + z ≤ Gain.limitAt strict w

-- Explicit sufficient tests. The four ceilings are proof goals.
theorem rowG (z : ℚ)
    (om : both tightG id - three id + z ≤ 81048/10^6)
    (op : both tightG price - three price + z ≤ 6392/10^6)
    (rm : restThree 12 id ≤ 203839/10^6)
    (rp : restThree 7 price ≤ 40229/10^7) :
    direct true tightG z := by
  have m := priceAndMean.2.2.2
  have s := (savings (by linarith only [m,rm])).1
  constructor
  · apply le_trans _ (show 284966/10^6 ≤ RootInactive.room tightG by decide +kernel)
    linarith only [om,rm,m]
  · apply le_trans _ (show 10449/10^6 ≤ Gain.limitAt true tightG by decide +kernel)
    linarith only [op,rp,s]

theorem exactWitness {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    {q : ℕ} {a : Trial I q} {p z : ℚ} {w : Row}
    {L : Distinct.Layout J K} {x : J → I → ℚ} {other b : I → ℚ}
    (hw : w ∈ tightTable) (hz : 0 ≤ z) (num : direct false w z)
    (t : Inputs L a p w z x other b) :
    Witness a p w z x other := by
  refine ⟨t.light,t.extra,t.nn,t.law,t.cover,?_,t.high,?_,t.reduction⟩
  · rw [t.light]
    exact t.clipped.bound hw
  have u : a.tape.ev (sumAt x) ≤ 1/2 := (t.law id rfl (fun _ h => h)).trans
    (((le_add_of_nonneg_right hz).trans num.1).trans (smallMean w hw))
  have u0 : 0 ≤ a.tape.ev (sumAt x) := sum_nonneg fun i _ =>
    mul_nonneg (a.tape.pos i) (sum_nonneg fun j _ => t.nn j i)
  have pair : pairs a.tape.toLaw x ≤ 251/1000 := by
    linarith only [t.raw.bound hw,pow_le_pow_left₀ u0 u 2]
  have d := charge hw t.law t.nn ((le_add_of_nonneg_right hz).trans num.2)
  have r := mono a.tape.toLaw t.comparison
  simp only [fun i => mul_comm ((a.earlyScore i)^2) (scale^2),add,mul] at r
  apply le_of_mul_le_mul_left _ (show 0 < scale^2 by have := scale_pos; positivity)
  linarith only [d,r,t.remainder,pair]

theorem directly (strict : Bool) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, direct strict w (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (κ : K × Sample P → Law I)
        (a : Trial (State K I) q) (other b : State K I → ℚ),
        Replay ν bad κ a p w (z w) other b) :
    p ≤ q * (Gain.goal strict/2^127) := by
  obtain ⟨w,hw,l,h⟩ := tightCovered q lo hi
  obtain ⟨K,I,fk,fi,ν,bad,κ,a,other,b,g⟩ := game w hw l h
  have i := g.items (CountCert.counts _ w hw)
  have limit : Gain.limitAt strict w ≤ Flex.budget w := by
    cases strict
    · exact le_rfl
    · exact (Gain.validRows w hw).1
  have n := num w hw
  have pay := n.2
  have link' := link (pos w hw) (exactWitness hw (pos w hw) ⟨n.1,pay.trans limit⟩ i)
  apply Gain.step hw l h strict link'
  · exact RootInactive.within w hw _ (pos w hw) n.1 (pay.trans limit)
  · simp only [Flex.payAll,Shared.payAll,pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay
#print axioms rowG
#print axioms directly
end
end Short2755.Primary.RootGame.Assemble
