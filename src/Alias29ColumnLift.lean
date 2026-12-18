import Alias29ColumnJoint
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

variable {D Msg : Type} [DecidableEq Msg] (g : Game D) (adv : Adv Salt Msg D) (q L : ℕ) (w : Row)
variable [Fintype Msg]
def jointValue (aux : Aux D Msg) :=
  expectedValue (sampleList g.dist L) fun b =>
    expectedValue (sampleList g.dist w.cap) fun e =>
      expectedValue (run (config g) adv q L (initSt b e)) (joint g aux b e)

structure Comparison (amount : ℝ≥0∞) where
  aux : Aux D Msg
  small : ∀ b e t, aux b e t ≤ 1
  cover : amount ≤ jointValue g adv q L w aux
  fixed : ∀ b e, b.length = L → e.length = w.cap → Fixed g adv q L aux b e

theorem lift {amount : ℝ≥0∞} (c : Comparison g adv q L w amount) :
    amount ≤ ENNReal.ofReal ((sample g adv q L w).law.ev (charge g adv q L w):ℝ) := by
  have eq := (sample g adv q L w).lift (fun t =>
      cost (price g (t.1++t.2.1)) q +
        leave g.covered q w.cap t.1 t.2.1 t.2.2.core.early.length)
    (fun t => by
      obtain ⟨lo,hi,_⟩ := rates g (t.1++t.2.1)
      exact add_nonneg (bounds lo hi q).1 (leaveNN _ _ _ _ _ _))
  refine c.cover.trans (le_trans ?_ eq.ge)
  unfold jointValue
  simp only [blind,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono_of_support
  intro b hb
  apply expectedValue_mono_of_support
  intro e he
  have bl := sampleList_length_of_mem _ _ _ hb
  have el := sampleList_length_of_mem _ _ _ he
  exact perTapeJoint g adv q L w c.aux b e bl el (c.small b e) (c.fixed b e bl el)

theorem compare {amount : ℝ≥0∞}
    (c : ∀ L, permitted q L → ∀ w : Row, Comparison g adv q L w amount) :
    amount ≤ posted g adv q := by
  exact le_iInf fun L => le_iInf fun h => le_iInf fun w => lift g adv q L w (c L h w)
#print axioms compare
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
