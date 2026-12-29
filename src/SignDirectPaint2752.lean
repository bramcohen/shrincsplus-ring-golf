import SignDirectAverage2752

namespace Uniform2752.GiveUp.DirectAverage
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Shortage (Ans)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Placement)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Uniform2752.FreshRetry (sumShare ceiling)
open Uniform2752.CarryPath (share)
open ShrincsGolfCandidate.Match Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {D : Finset Query} {J : Type} [Fintype J] [DecidableEq J]

variable (L : Set D) (old : D → Ans) (p : Placement D J)

def pull : Placement D J where
  pick x := p.pick (Refresh.paint L old x)
  fixed := by
    intro x y same
    apply p.fixed
    intro d out
    unfold Refresh.paint
    split
    · rfl
    · exact same d out

theorem commute (x : D → Ans) (v : J → Ans)
    (away : ∀ j, p.pick (Refresh.paint L old x) j ∉ L) :
    Refresh.paint L old ((pull L old p).install x v) =
      p.install (Refresh.paint L old x) v := by
  funext d
  by_cases hit : ∃ j, p.pick (Refresh.paint L old x) j = d
  · obtain ⟨j,rfl⟩ := hit
    rw [p.fresh, Refresh.paintNew L old _ (show p.pick (Refresh.paint L old x) j ∈ Lᶜ from away j)]
    exact (pull L old p).fresh x v j
  have out : ¬ ∃ j, (pull L old p).pick x j = d := hit
  have miss : p.install (Refresh.paint L old x) v d = Refresh.paint L old x d := dif_neg hit
  rw [miss]
  unfold Refresh.paint
  split
  · rfl
  · exact dif_neg out

theorem painted {i : Fin 4} {B : (D → Ans) → Prop}
    (away : ∀ x j, p.pick (Refresh.paint L old x) j ∉ L)
    (row : ∀ x, Reuse.Mask.Local i.val J
      (fun v => B (p.install (Refresh.paint L old x) v))) :
    pr (fun x => B (Refresh.paint L old x)) ≤ (share i.val : ℝ) := by
  apply block (pull L old p)
  intro x
  simp only [commute L old p x _ (away x)]
  exact (row x).bound i.isLt

structure Inside (locked : Set D) (prior : D → Ans) (i : Fin 4)
    (B : (D → Ans) → Prop) where
  Site : Type
  finite : Fintype Site
  eq : DecidableEq Site
  place : Placement D Site
  away : ∀ x j, place.pick (Refresh.paint locked prior x) j ∉ locked
  row : ∀ x, @Reuse.Mask.Local i.val Site finite eq
    (fun v => B (place.install (Refresh.paint locked prior x) v))

theorem Inside.bound {locked : Set D} {prior : D → Ans} {i : Fin 4}
    {B : (D → Ans) → Prop} (r : Inside locked prior i B) :
    pr (fun x => B (Refresh.paint locked prior x)) ≤ (share i.val : ℝ) := by
  let _ := r.finite
  let _ := r.eq
  exact painted locked prior r.place r.away r.row

structure StageRows (locked : Set D) (prior : D → Ans) (E : (D → Ans) → Prop) where
  bad : Fin 4 → (D → Ans) → Prop
  cover : ∀ x, E x → bad 0 (Refresh.paint locked prior x) ∨
    bad 1 (Refresh.paint locked prior x) ∨ bad 2 (Refresh.paint locked prior x) ∨
    bad 3 (Refresh.paint locked prior x)
  inside : ∀ i, Inside locked prior i (bad i)

def StageRows.four {locked : Set D} {prior : D → Ans} {E : (D → Ans) → Prop}
    (r : StageRows locked prior E) : Four E where
  bad i x := r.bad i (Refresh.paint locked prior x)
  cover := r.cover
  bound i := (r.inside i).bound

end
end Uniform2752.GiveUp.DirectAverage
