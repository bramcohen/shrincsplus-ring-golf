import Uniform2754ChainRepairGapDisintegrate
import Uniform2754ChainRepairGapPatch
import Uniform2754ChainRepairGapResample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
open Cut
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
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

variable {k : Fin 3} {n : ℕ}
def priorDuty (z : Core k) (b : ℕ) (e : Bool) (a : Fin n → Core k) :=
  e=true → 0<4*b ∧ supply (routeOf k z) (routeOf k ∘ a) (4*b)

theorem lastBefore (z : Core k) (b : ℕ) (e : Bool) (a : Fin n → Core k) (r : Ranks (Fin n)) :
    before (routeOf k z) (routeOf k ∘ a) b b e r ↔ priorDuty z b e a :=
  ⟨And.left,fun u => ⟨u,fun t l d => by omega⟩⟩

def volume (j b : ℕ) (z : Core k) (r : Ranks (Fin n)) :=
  (avg fun s => Masks.ind (sameRanks b r s))*(avg fun y => Masks.ind (sameCore (j+1) z y))

theorem enterEq (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (a : Fin n → Core k) (P : Occurrence) :
    entered (routeOf k z) b (resample k n j P z) b r e (routeOf k ∘ a) =
      Masks.ind (priorDuty z b e a) * avg (fun s =>
        avg fun y => observedAt k n P (patchCore (j+1) z y) a (clamp b r s)) := by
  have q : fromPath k ∘ (routeOf k ∘ a)=a := by funext m;simp [fromRoute]
  rw [entered,←avgTimes]
  refine congrArg avg (funext fun s => ?_)
  simp only [localFee,resample,q,lastBefore,Masks.ind]
  split <;> simp

theorem weighted (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (a : Fin n → Core k) (P : Occurrence) :
    volume j b z r * entered (routeOf k z) b (resample k n j P z) b r e (routeOf k ∘ a) =
    Masks.ind (priorDuty z b e a) * avg (fun s => Masks.ind (sameRanks b r s) *
      avg (fun y => Masks.ind (sameCore (j+1) z y) * observedAt k n P y a s)) := by
  rw [enterEq,mul_left_comm,volume,mul_assoc,←avgTimes]
  refine congrArg (Masks.ind (priorDuty z b e a) * ·) ?_
  have sw (s : Ranks (Fin n)) := shell (j+1) z (fun y => observedAt k n P y a s)
  simp_rw [←sw]
  exact rankShell b r (fun s => (avg fun y => Masks.ind (sameCore (j+1) z y)) *
    avg fun y => observedAt k n P (patchCore (j+1) z y) a s)
#print axioms weighted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
