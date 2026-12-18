import Uniform2754HighSourceOrbitLaneMap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

private theorem listIndex {X : Type} (L : List X) (f : X → ℚ) :
    (∑ i : Fin L.length,f (L.get i))=(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change (∑ i : Fin (L.length+1),f ((a::L).get i))=_
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (f a + ·) ih

variable (S : Rolling.Step) (z : Census)
abbrev EdgeTag :=
  Σ p : ↥S.source,Σ i : Fin (S.menu p.val).length,LaneTag ((S.menu p.val).get i) p.val

def edgePrice (r : EdgeTag S) :=
    byLabel S.last ((S.menu r.1.val).get r.2.1) r.1.val z r.2.2

theorem edgeMap (T : Table) :
    (∑ r : EdgeTag S,edgePrice S z r*T r.1.val)=roll S T z := by
  unfold roll
  conv_rhs => rw [←sum_attach]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_sigma]
  dsimp only [edgePrice]
  simp_rw [←sum_mul,laneMap]
  rw [mul_comm]
  exact congrArg (T p.val * ·) (listIndex (S.menu p.val) (fun w => Rolling.lane S.last w p.val z))

theorem edgePositive (r : EdgeTag S) : 0≤edgePrice S z r := by
  let w := (S.menu r.1.val).get r.2.1
  have v : w.valid := S.valid _ r.1.property w (List.get_mem _ _)
  have a : 0 ≤ w.rank := v.2.2.2.1
  have b : 0 ≤ w.marker := v.2.2.2.2
  unfold edgePrice byLabel channel
  split
  · split <;> positivity
  exact le_rfl

theorem edgeLoad (r : EdgeTag S) (h : edgePrice S z r≠0) : r.1.val.load≤z.load := by
  let w := (S.menu r.1.val).get r.2.1
  have v : w.valid := S.valid _ r.1.property w (List.get_mem _ _)
  unfold edgePrice byLabel channel at h
  split at h
  next a =>
    rw [←a.2,conservation v a.1]
    omega
  exact False.elim (h rfl)
#print axioms edgeMap
#print axioms edgePositive
#print axioms edgeLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
