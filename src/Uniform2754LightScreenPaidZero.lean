import Alias29ColumnLift

/-! UNTESTED. Zero credit and the `Fixed` field.

`Fixed g adv q L aux b e` is a `Witness` for the expected value of `main g aux b e`, which is one on a seen main call and `aux b e t` otherwise. It is monotone in `aux`: a smaller auxiliary function gives a smaller
`main`, hence a smaller amount to cover (`fixed_mono`). So the zero auxiliary function has `Fixed` whenever any auxiliary function with `Fixed` exists (`fixed_zero_of`), and a zero-amount `Comparison`
exists as soon as any `Comparison` of the same data does (`Comparison.zero`): take `aux = 0`, cover by `zero_le`. This does not make `Fixed` free at zero credit. With `aux = 0` the amount is the probability
of a seen main call, and `Witness` asks that it is at most `cost (price g (b++e)) q`: that bound is the real content of `HiddenScalar`'s `directWitness` (its premise `e`) and is not shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- UNTESTED. A witness for a smaller amount. -/
def Witness.weaken {x : ℚ} {q : ℕ} {a b : ℝ≥0∞} (h : Witness x q a) (e : b ≤ a) : Witness x q b where
  S := h.S
  finite := h.finite
  law := h.law
  hist := h.hist
  reward := h.reward
  covers := e.trans h.covers
  terminal := h.terminal

variable {D Msg : Type} [DecidableEq Msg] (g : Game D) (adv : Adv Salt Msg D) (q L : ℕ)

/-- UNTESTED. `main` is monotone in the auxiliary function. -/
theorem main_mono (aux aux' : Aux D Msg) (b e : List D) (t : St Salt Msg D) (h : aux b e t ≤ aux' b e t) :
    main g aux b e t ≤ main g aux' b e t := by
  unfold main
  split
  · exact le_rfl
  · exact h

/-- UNTESTED. `Fixed` passes to a smaller auxiliary function, pointwise on the support of the run. -/
def fixed_mono (aux aux' : Aux D Msg) (b e : List D) (h : ∀ t, aux b e t ≤ aux' b e t)
    (f : Fixed g adv q L aux' b e) : Fixed g adv q L aux b e :=
  Witness.weaken f (expectedValue_mono_of_support (fun t _ => main_mono g aux aux' b e t (h t)))

/-- UNTESTED. `Fixed` for the zero auxiliary function follows from `Fixed` for any auxiliary function. -/
def fixed_zero_of (aux : Aux D Msg) (b e : List D) (f : Fixed g adv q L aux b e) :
    Fixed g adv q L (fun _ _ _ => 0) b e :=
  fixed_mono g adv q L _ aux b e (fun _ => bot_le) f

variable (w : Row)

/-- UNTESTED. A zero-amount comparison exists whenever a comparison of the same data does. -/
def Comparison.zero {amount : ℝ≥0∞} (c : Comparison g adv q L w amount) : Comparison g adv q L w 0 where
  aux := fun _ _ _ => 0
  small _ _ _ := zero_le_one
  cover := bot_le
  fixed b e hb he := fixed_zero_of g adv q L c.aux b e (c.fixed b e hb he)

#print axioms main_mono
#print axioms fixed_zero_of
#print axioms Comparison.zero
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
