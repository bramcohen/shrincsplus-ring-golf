import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 10000
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest ShrincsGolf

variable (ideal : Algorithms) (player : Player) (Q : ℕ) (D : Finset Query)
abbrev Seed := SecretKey × (D → Ans)
def original : ProbComp (Seed D) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let x ← tableDraw D
  pure (sk,x)

structure Order where
  left : SecretKey → Placement D Sites
  root : SecretKey → Placement D Unit
def routed (order : Order D) (z : Seed D) (v : Sites → Ans) (y : Ans) :=
  withKey ideal player Q z.1
    (extend D ∅ ((order.root z.1).install ((order.left z.1).install z.2 v) (fun _ => y)))

abbrev Pay := Seed D → (Sites → Ans) → Ans → ℚ
def charged (g : Pay D) (z : Seed D) :=
  ENNReal.ofReal (umean (Sites → Ans) (fun v => umean Ans (g z v)):ℝ)

theorem reinsert (ok : domain ideal player ⊆ D) (order : Order D) :
    Pr[wins Q | experiment ideal player] =
      expectedValue (original D) (charged D (routed ideal player Q D order)) := by
  rw [eager ideal player Q D ok,original,expectedValue_bind]
  apply congrArg (expectedValue _)
  funext sk
  simp only [expectedValue_bind,expectedValue_pure]
  rw [Placement.pair (order.left sk) (order.root sk)]
  let f := fun x : D → Ans => umean (Sites → Ans) fun v => umean Ans fun y =>
    routed ideal player Q D order (sk,x) v y
  have p : ∀ x, 0 ≤ f x := fun x =>
    umean_nonneg fun v => umean_nonneg fun y => (chance_ok _ _).1
  exact (tableMean D f p).symm

variable (plan : Seed D → Column.Top.Plan Sites) (reward : Pay D)
def chosen (z : Seed D) (v : Sites → Ans) :=
  ((Column.Top.policy (plan z)).choose (Column.view (Column.map Column.decode v))).isSome

theorem split_charge (order : Order D) (loss : Pay D) (pos : ∀ z v y, 0 ≤ reward z v y)
    (cover : ∀ z v y, routed ideal player Q D order z v y ≤
      (if chosen D plan z v then reward z v y else 0) + loss z v y)
    (z : Seed D) :
    charged D (routed ideal player Q D order) z ≤
      selected plan reward z + charged D loss z := by
  rw [selected_eq plan reward pos]
  unfold charged
  refine le_trans ?_ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rw [←Rat.cast_add]
  apply (Rat.cast_le (K:=ℝ)).mpr
  unfold Column.realPay
  conv_rhs =>
    lhs
    rw [sameMean (A:=Sites → Ans) _ (inferInstanceAs (Fintype (Sites → Ans)))]
  rw [←umean_add]
  apply umean_mono
  intro v
  have h := umean_mono (cover z v)
  rw [umean_add] at h
  refine h.trans ?_
  apply add_le_add_left
  unfold chosen
  cases (Column.Top.policy (plan z)).choose (Column.view (Column.map Column.decode v)) <;> simp [umean_const]
#print axioms reinsert
#print axioms split_charge
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
