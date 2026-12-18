import Uniform2754ChainRepairFastVisit
import Uniform2754ChainRepairFastProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open _root_.Alias29.Radix
def fast (x : Source) (k d R s : ℕ) :=
  match x with
  | none => packedVisit k d R (bits s)
  | some j => packedExact j.val k d R (bits s)

theorem fastEq (x : Source) (k d R : ℕ) (s : Fin 16) :
    fast x k d R s.val=probe x k d (masks s) R := by
  cases x with
  | none => exact visitEval _ _ _ _
  | some j =>
    unfold fast
    rw [←flagged s]
    exact exactEval j _ _ _ _

theorem fieldDiv (B v i : ℕ) : unpack B v i=v/B^i%B := by
  induction i generalizing v with
  | zero => simp [unpack]
  | succ i ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']

def scan (x : Source) (k d R : ℕ) (blob : ℕ → ℕ) :=
  sweep (fun s =>
    decide (fast x k d 1 s<R) &&
    sweep (fun i => fast x k d R s/R^i%R == subtotal R blob s i) (k+d+1)) 16

theorem audit (x : Source) (k d R : ℕ) (blob : ℕ → ℕ) (g : scan x k d R blob=true) :
    VerifyGrid x k d R (field R blob) := by
  intro S
  obtain ⟨s,rfl⟩ := masks.surjective S
  have t := (sweepEq _ _).mp g s.val s.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq,sweepEq,beq_iff_eq,fastEq] at t
  refine ⟨t.1,fun i h => ?_⟩
  rw [fieldDiv,←subtotalEq]
  exact t.2 i (by omega)
#print axioms audit

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

