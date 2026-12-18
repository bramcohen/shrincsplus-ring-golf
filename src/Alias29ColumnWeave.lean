import Alias29ColumnCleanTags
namespace Alias29.Shortage.Replay
open ShrincsGolf OracleSpec OracleComp Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Final
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book frame msg
variable {D : Finset Query}
def weave (x : D → Ans) (g : Hash) : D → Ans := fun d => if (frame d.val).isSome then g d.val else x d
def Extends (D : Finset Query) := ∀ r m, msg r m ∈ D
theorem table_at (x : D → Ans) (d : D) : table x d.val = x d := by
  unfold table extend
  simp [d.property]
theorem table_weave (x : D → Ans) (g : Hash) (q : Query) (e : frame q = none) :
    table (weave x g) q = table x q := by
  unfold table extend
  split
  · simp only [weave,e,Option.isSome_none,Bool.false_eq_true,if_false]
  rfl
theorem all_weave (complete : Extends D) (x : D → Ans) (g : Hash) :
    table (weave x g) = splice (table x) g := by
  funext q
  cases e : frame q with
  | none =>
    rw [table_weave x g q e]
    unfold splice stitch
    rw [e]
    rfl
  | some key =>
    obtain ⟨r,m⟩ := key
    have mem : q ∈ D := (frame_eq.mp e) ▸ complete r m
    change table (weave x g) (⟨q,mem⟩ : D).val = _
    rw [table_at]
    unfold weave splice stitch
    dsimp only
    rw [e]
    rfl

theorem install_weave {J : Type} (p : Placement D J) (x : D → Ans) (g : Hash)
    (fix : p.pick (weave x g) = p.pick x)
    (clean : ∀ i, frame (p.pick x i).val = none) (v : J → Ans) :
    p.install (weave x g) v = weave (p.install x v) g := by
  funext d
  unfold Placement.install
  rw [fix]
  by_cases e : ∃ i, p.pick x i = d
  · have no := clean e.choose
    rw [e.choose_spec] at no
    simp only [weave,no,Option.isSome_none,Bool.false_eq_true,if_false,dif_pos e]
  · simp only [weave,dif_neg e]
#print axioms install_weave
#print axioms all_weave
end
end Alias29.Shortage.Replay
