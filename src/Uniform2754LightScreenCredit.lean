import Alias29ColumnLocalAvg

/-! UNTESTED. The least `aux` that covers the supported credits, and the fact that `Fixed` does not constrain it from below.

`LocalTest.fix` asks, for each supported draw `(r,T)` whose last view `b` has a remainder, that `credit r T <= aux {b with otherBad := false}`. The least view function with this property is
the supremum of the credits of the draws that share the view `c` (after `otherBad := false`) and have a remainder: `leastAux`. It is at most one when the supported credits are
(`leastAux_small`), it is below every `aux` that satisfies the fix condition (`leastAux_le`), and it satisfies the fix condition itself (`credit_le_leastAux`), so `LocalTest` holds for it
whenever it holds for some `aux` (`LocalTest.of_least`). `Fixed` is a witness for a bound on the expectation of `main`, which is monotone in `aux`, so a smaller `aux` keeps it
(`Fixed.mono`): the constraint `Fixed` bounds `aux` from above, not below, and the least choice is the easiest one for it; the constant one is the hardest. The predicate `P` selects the
draws that are tested (in `assess`, the supported draws with a retry term different from one). Whether `Fixed` holds for the least `aux` of the actual plan, that is, a witness
for the bound on the main term, is not shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {D Msg : Type} [DecidableEq Msg]

/-- UNTESTED. A witness for an amount is a witness for any smaller amount. -/
theorem Witness.mono {x : ℚ} {q : ℕ} {a b : ℝ≥0∞} (h : b ≤ a) (w : Witness x q a) : Witness x q b :=
  ⟨w.S,w.finite,w.law,w.hist,w.reward,h.trans w.covers,w.terminal⟩

/-- UNTESTED. The main term is monotone in the auxiliary function. -/
theorem main_mono (g : Game D) (aux aux' : Aux D Msg) (h : ∀ b e t, aux' b e t ≤ aux b e t)
    (b e : List D) (t : St Salt Msg D) : main g aux' b e t ≤ main g aux b e t := by
  unfold main
  split_ifs
  · exact le_rfl
  · exact h b e t

/-- UNTESTED. `Fixed` for an auxiliary function gives `Fixed` for every pointwise smaller one. -/
theorem Fixed.mono (g : Game D) (adv : Adv Salt Msg D) (q L : ℕ) {aux aux' : Aux D Msg}
    (h : ∀ b e t, aux' b e t ≤ aux b e t) {b e : List D} (f : Fixed g adv q L aux b e) :
    Fixed g adv q L aux' b e :=
  Witness.mono (expectedValue_mono _ fun t => main_mono g aux aux' h b e t) f

end
end Short2755.Primary.RootGame.Alias29.External.Stopped

namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (sk : SecretKey)
open Stopped Windows RateAudit Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey) (g : Game Answer)

namespace Local

/-- UNTESTED. The least view function covering the credits of the tested draws that have a remainder. -/
def leastAux (G : Starts → DigTab → Hash) (P : Starts → DigTab → Prop)
    (credit : Starts → DigTab → ℝ≥0∞) : View → ℝ≥0∞ := fun c =>
  ⨆ r, ⨆ T, ⨆ _ : P r T ∧ remainder w (G r T) sk (config g) r T pk g
      (lastView w (config g) r T a Q L s pk) ∧
    {lastView w (config g) r T a Q L s pk with otherBad := false} = c, credit r T

variable (G : Starts → DigTab → Hash) (P : Starts → DigTab → Prop)
    (credit : Starts → DigTab → ℝ≥0∞) (r : Starts) (T : DigTab)

/-- UNTESTED. The fix condition holds for the least function at every tested draw with a remainder. -/
theorem credit_le_leastAux (hP : P r T)
    (rem : remainder w (G r T) sk (config g) r T pk g (lastView w (config g) r T a Q L s pk)) :
    credit r T ≤ leastAux w sk a Q L s pk g G P credit
      {lastView w (config g) r T a Q L s pk with otherBad := false} :=
  le_iSup_of_le r (le_iSup_of_le T (le_iSup_of_le ⟨hP,rem,rfl⟩ le_rfl))

/-- UNTESTED. The least function is below every function that satisfies the fix condition at the tested draws. -/
theorem leastAux_le (aux : View → ℝ≥0∞)
    (fix : ∀ r T, P r T →
      remainder w (G r T) sk (config g) r T pk g (lastView w (config g) r T a Q L s pk) →
      credit r T ≤ aux {lastView w (config g) r T a Q L s pk with otherBad := false}) :
    ∀ c, leastAux w sk a Q L s pk g G P credit c ≤ aux c := by
  intro c
  refine iSup_le fun r => iSup_le fun T => iSup_le fun hc => ?_
  obtain ⟨hP,rem,e⟩ := hc
  subst e
  exact fix r T hP rem

/-- UNTESTED. The least function is at most one when the tested credits are. -/
theorem leastAux_small (hs : ∀ r T, P r T → credit r T ≤ 1) :
    ∀ c, leastAux w sk a Q L s pk g G P credit c ≤ 1 := by
  intro c
  refine iSup_le fun r => iSup_le fun T => iSup_le fun hc => ?_
  exact hs r T hc.1

/-- UNTESTED. `LocalTest` for some auxiliary function gives `LocalTest` for the least one at every tested draw. -/
theorem LocalTest.of_least (aux : View → ℝ≥0∞) (hP : P r T)
    (t : LocalTest w sk a Q L s pk g G credit aux r T) :
    LocalTest w sk a Q L s pk g G credit (leastAux w sk a Q L s pk g G P credit) r T :=
  ⟨t.kg,t.mirror,t.paid,fun rem => credit_le_leastAux w sk a Q L s pk g G P credit r T hP rem⟩

/-- UNTESTED. `Fixed` for an auxiliary function that dominates the least one holds for the least one: `Fixed` does not bound it from below. -/
theorem fixed_least (aux : View → ℝ≥0∞) (hle : ∀ c, leastAux w sk a Q L s pk g G P credit c ≤ aux c)
    (adv : Adv Salt Message Answer) (q : ℕ) (b e : List Answer)
    (f : Fixed g adv q L (observedCore aux) b e) :
    Fixed g adv q L (observedCore (leastAux w sk a Q L s pk g G P credit)) b e :=
  Fixed.mono g adv q L (fun _ _ t => hle _) f

#print axioms credit_le_leastAux
#print axioms leastAux_le
#print axioms leastAux_small
#print axioms LocalTest.of_least
#print axioms fixed_least
#print axioms Stopped.Fixed.mono
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
