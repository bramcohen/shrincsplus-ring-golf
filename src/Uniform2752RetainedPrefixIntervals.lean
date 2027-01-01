import Uniform2752RetainedPrefixInterval

/-! The three checks for an ordered list of intervals are observation,
compatibility with the last release and a cap on the residual sum.
The matching retains exactly the source keys of the excess terms. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X] {n q u : ℕ}
    (hw : u ≤ 2049) (o : Fin u) (B : Finset (Fin q)) (tape : I → Fin q → Tape45 u)
    (p : X → Interval) (pick : X → I → Fin q)
    (base : X → ℚ) (extra : X → X → ℚ)
    (pos : ∀ x, 0 ≤ base x) (nn : ∀ x y, 0 ≤ extra x y)
    (order : Fin n → X) (D : Finset I)

def requests (t : Fin n) := ask o B p pick base extra pos nn (order t)

theorem intervals_matching (width : 2 ≤ u)
    (stamp : X → ℕ) (time : ∀ t, stamp (order t) = t.val)
    (same : ∀ i ∈ D, ∀ l, (tape i l).1 = o ↔ l ∈ B)
    (recover : ∀ i ∈ D, ∀ j ∈ D, tape i = tape j →
      (∀ t, pick (order t) i = pick (order t) j) → i = j)
    (obs : ∀ t l F, (∀ y ∈ F, ∃ j ∈ D, pick (order t) j = l ∧ tape j l = y) →
      (p (order t)).observes hw F)
    (localBound : ∀ t : Fin n, ∀ i ∈ D,
      let x := order t
      let s := seen (requests o B p pick base extra pos nn order) D t.val i
      (p x).compatible (prior o B p s (pick x i)) ∧
      ∑ l, residual o B p pick extra x s l ≤ base x) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤
      share u q B.card * matchTotal
        (fun t => (requests o B p pick base extra pos nn order t).record.contact) univ := by
  let a := requests o B p pick base extra pos nn order
  refine schedule_matching hw o B tape a D (fun x => (p x).finish)
    (fun x => (p x).dst) width stamp time same recover ?_
  intro t i hi
  obtain ⟨compatible,cap⟩ := localBound t i hi
  refine ⟨cap,?_⟩
  intro E F sub hs M old
  exact raise_rate hw o B old
    ((p (order t)).pay hw o B compatible sub (obs t _ F hs) old)
    (quote_rate o B p pick base extra pos nn (order t) _ i (seen_self a D t.val i hi))

#print axioms intervals_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
