import Alias29ColumnOrdered
namespace Alias29.Shortage.Final
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
set_option maxRecDepth 11000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 650000
noncomputable section
variable {D : Finset Query} {A : Type} (w : Setup D A)
def leftTable (z : Seed D) (v : Sites → Ans) := (w.schedule z.1).left.install z.2 v
def pick (z : Seed D) (v : Sites → Ans) :=
  (Top.policy ((search w).plan z)).choose (view (map decode v))
def Realizes (z : Seed D) (v : Sites → Ans) :=
    ∀ i y, pick w z v = some (i,y) →
      ∃ t, evalWithAnswerFn (table (leftTable w z v)) (w.plan z.1).root = some t ∧
        ((w.plan z.1).left t).toNat = number (decode (v i)) ∧ ((w.plan z.1).right t).toNat = y.val

theorem opening (z : Seed D) (v : Sites → Ans) (a : Ans)
    {ctx : A → RiscvZkvm.Rv64.MachineState → Prop} (h : Tree.Shared (w.plan z.1) ctx z.1)
    (m : Realizes w z v) {i : Sites} {y : Top.Right} (e : pick w z v = some (i,y)) :
    let q := number (decode (v i))
    let x := (search w).patched z v a
    ∃ pk, (evalWithAnswerFn (table x) (candidate.run .keygen z.1)).output = some pk ∧
      pk.toNat = Alt131.residue q y.val + 5*(reduce a).val ∧
      Alt131.checkedJoin pk.toNat y.val (q/524288/5) = some q := by
  obtain ⟨t,good,le,re⟩ := m i y e
  have matchLow := (Top.policy ((search w).plan z)).matched (view (map decode v)) i y e
  have bound := (components (decode (v i))).1
  have low : number (decode (v i)) % 524288 = y.val % 524288 :=
    (components (decode (v i))).2.1.trans matchLow
  rw [←le] at bound
  rw [←le,←re] at low
  have ht := checked w.roots (w.fresh z.1) h (leftTable w z v) a t good bound low
  dsimp only at ht
  rw [le,re] at ht
  exact ht
#print axioms opening
end
end Alias29.Shortage.Final
