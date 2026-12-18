import Uniform2754ChainRepairGapDisintegrate
import Uniform2754ChainRepairGapPatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {k : Fin 3} {H : Type} [Fintype H] [DecidableEq H]

def sameCore (t : ℕ) (z : Core k) (y : Core k) : Prop :=
  y.1=z.1 ∧ ∀ i : Fin 44,i.val<t → y.2 i=z.2 i

def sameRanks (c : ℕ) (r s : Ranks H) : Prop :=
  ∀ i : Fin 11,i.val<c → s.1 i=r.1 i ∧ s.2 i=r.2 i

theorem shell (t : ℕ) (z : Core k) (f : Core k → ℚ) :
    (avg fun y => Masks.ind (sameCore t z y))*avg (fun y => f (patchCore t z y)) =
      avg (fun y => Masks.ind (sameCore t z y)*f y) := by
  let : Nonempty (Core k) := ⟨(draw k (Classical.arbitrary _)).1⟩
  refine disintegrate (patchCore t) _ (double t) ?_ _ _ ?_
  · intro x y
    simp only [sameCore,patchCore]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun u => by rw [if_pos u]
  intro x y h
  refine Prod.ext h.1 ?_
  funext i
  simp only [patchCore]
  split
  · exact h.2 i (by assumption)
  rfl

theorem rankShell (c : ℕ) (r : Ranks H) (f : Ranks H → ℚ) :
    (avg fun s => Masks.ind (sameRanks c r s))*avg (fun s => f (clamp c r s)) =
      avg (fun s => Masks.ind (sameRanks c r s)*f s) := by
  let : Nonempty (Ranks H) := ⟨r⟩
  refine disintegrate (clamp c) _ ?_ ?_ _ _ ?_
  · intro x y
    apply Prod.ext <;> funext i <;> simp only [clamp] <;> split <;> rfl
  · intro x y
    simp only [sameRanks,clamp]
    exact forall_congr' fun i => forall_congr' fun u => by simp [u]
  intro x y h
  apply Prod.ext <;> funext i <;> by_cases e : i.val<c
  all_goals first | simp [clamp,e,(h i e).1,(h i e).2] | simp [clamp,e]
#print axioms shell
#print axioms rankShell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
