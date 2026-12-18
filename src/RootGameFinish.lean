import RootGamePool
import RootGameCompare
namespace Short2755.Primary.RootGame
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit
open Grid.Join.CoverageSplit.RootInactive (both pooled kept room)
open _root_.Short2755.Primary.Grid.Join.Measure
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section

-- All response terms refer to the same joint probability space.
structure Witness {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q : ℕ} (a : Trial I q) (p : ℚ) (w : Row) (z : ℚ)
    (x : J → I → ℚ) (other : I → ℚ) : Prop where
  light : a.light = sumAt (litAt x)
  extra : a.extra = paidAt x z other
  nn : ∀ j i, 0 ≤ x j i
  law : Counts a.tape.toLaw w x
  cover : ∀ i, a.tape.mx i ≤ max Alt131.c (a.light i) + a.extra i
  pair : pairs a.tape.toLaw (litAt x) ≤ (1+1/10^6)*(a.tape.ev a.light)^2
  high : a.tape.ev other ≤ acc*Cap.U w + Cap.F w
  early : a.tape.ev (fun i => (a.earlyScore i)^2) ≤ w.second
  reduction : ∃ (y : ℕ) (f : ℕ → Fin 5 → ℚ) (out residual : I → ℚ),
    (∀ u j, 0 ≤ f u j) ∧ p ≤ uniform y f ∧
    Alt131.Bucket.rectangle f ≤ a.tape.ev out ∧
    (∀ i, out i ≤ upper a w residual i) ∧ a.tape.ev residual ≤ leftOver q

theorem link {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q : ℕ} {a : Trial I q} {p : ℚ} {w : Row} {z : ℚ}
    {x : J → I → ℚ} {other : I → ℚ} (hz : 0 ≤ z)
    (h : Witness a p w z x other) : Link a p w (pooled w z) := by
  refine ⟨?_,h.early,h.reduction⟩
  rw [h.light,h.extra]
  exact pooledMoments a.tape w x z hz other h.nn h.law
    (by rw [←h.light,←h.extra]; exact h.cover) (by rw [←h.light]; exact h.pair) h.high

def bounded (w : Row) (p : Ledger.Combined.Plan) (z : ℚ) : Prop :=
  Ledger.Combined.weighted w (fun j => min (Ledger.Combined.routeMean j) (Ledger.Combined.cutMean j)) +
    (kept w id + 1/10^9) + z ≤ RootInactive.room w ∧
  Ledger.Combined.weighted w (fun j => Ledger.Combined.limit j p) +
    (kept w price + 1/10^9) + z ≤ Flex.budget w

theorem finish (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (plan : Row → Ledger.Combined.Plan) (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, bounded w (plan w) (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (I J : Type) (fi : Fintype I) (fj : Fintype J) (dj : DecidableEq J)
        (a : @Trial I fi q) (x : J → I → ℚ) (other : I → ℚ),
        @Witness I J fi fj dj q a p w (z w) x other) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply RootGame.close q lo hi p (fun w => pooled w (z w))
  · intro w hw
    have a := Ledger.Combined.compare w (plan w)
    apply RootInactive.within w hw _ (pos w hw)
    · exact (add_le_add (add_le_add a.1 (RootInactive.cut w hw id
        (fun _ _ _ => le_rfl))) le_rfl).trans (num w hw).1
    · exact (add_le_add (add_le_add a.2 (RootInactive.cut w hw price
        (fun _ _ h => Flex.fullIncrement h))) le_rfl).trans (num w hw).2
  · intro w hw l h
    obtain ⟨I,J,fi,fj,dj,a,x,y,b⟩ := game w hw l h
    exact ⟨I,fi,a,@link I J fi fj dj q a p w (z w) x y (pos w hw) b⟩
#print axioms finish
end
end Short2755.Primary.RootGame
