import Uniform2754OrderedPartialCell
import Uniform2754OrderedContinuingTickets
import Uniform2754OrderedContinuingCell
import Uniform2754OrderedContinuingSplice
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace PartialWord
open Reentry.Paired.Forest
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}
variable {B : ℕ}

open Reentry.Paired.Forest.Single.Native
def atTicket (s B : ℕ) (q : Ranks (Fin n)) (k : Fin 3) (x : Ticket) (A : Fin n → Finset (Core k)) :=
  (∑ a ∈ Fintype.piFinset (tickets A), avg (required s B (Event.path k x) (Event.path k ∘ a) q)) /
    (Fintype.card (Bucket n) : ℚ)

theorem cost (j B : ℕ) (P : Occurrence)
    (req : ∀ a x, P k n a x → Event.regular k a x)
    (z : Core k) (A : Fin n → Finset (Core k)) (q : Ranks (Fin n)) (x : Ticket) :
    (∑ a ∈ Fintype.piFinset A, fixedCell j B z q P a) /
      (Fintype.card (Fin n → Core k) : ℚ) ≤
    avg (fun y : Core k => atTicket (j+1) B q k
      (activeTicket k (patchCore (j+1) z y) B q.2 x) A) := by
  let F := fun (y : Core k) (a : Fin n → Core k) =>
    avg (required (j+1) B (routeOf k (patchCore (j+1) z y)) (routeOf k ∘ a) q)
  have one (y : Core k) :
      (∑ a ∈ Fintype.piFinset A, F y a) / (Fintype.card (Fin n → Core k) : ℚ) =
      atTicket (j+1) B q k (activeTicket k (patchCore (j+1) z y) B q.2 x) A := by
    rw [ticketSum,atTicket]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    have h := futureTicket (j+1) k (activeTicket k (patchCore (j+1) z y) B q.2 x) a
    simp only [activeTicket,Equiv.apply_symm_apply] at h
    unfold F required
    exact congrArg (fun f : Ranks (Fin n) → ℚ => avg (fun r => f (Paired.Forest.clamp B q r))) h
  simp_rw [←one]
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun a _ => fixed j B P req z a q) (by positivity)) ?_
  change (∑ a ∈ Fintype.piFinset A, avg (fun y => F y a)) / _ ≤ _
  unfold avg
  rw [←sum_div,←sum_div,sum_comm,div_right_comm]
#print axioms cost

end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
