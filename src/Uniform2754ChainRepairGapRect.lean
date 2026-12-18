import Uniform2754ChainRepairGapCells
import Uniform2754ChainRepairGapResample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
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
