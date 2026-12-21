import Uniform2754OrderedContinuingSplice
import Uniform2754OrderedEarlyGrid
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

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest

theorem completed (k : Fin 3) (x : Ticket) (c : PhysicalRanks.Column) :
    completePath (routeOf k (draw k x).1) c = completePath (Event.path k x) c := by
  have d : (fun i => if i<44 then (routeOf k (draw k x).1).dir i else
        if i=44 then c.1 else if i=45 then c.2.1 else false) =
      (fun i => if i<44 then (Event.path k x).dir i else
        if i=44 then c.1 else if i=45 then c.2.1 else false) := by
    funext i
    split
    · exact sameDir k x i (by assumption)
    rfl
  exact congrArg (fun d : ℕ → Bool => (⟨Nat.rec (motive := fun _ => Site)
    ((Event.path k x).site 0) (fun j y => _root_.Short2755.Primary.RootGame.Alias29.step y (d j)),d,fun _ => rfl⟩ : Path)) d

theorem futureTicket (s : ℕ) (k : Fin 3) (x : Ticket) (a : Bucket n) :
    future s (routeOf k (draw k x).1) (routeOf k ∘ (drawAll k (Fin n) a).1) =
      future s (Event.path k x) (Event.path k ∘ a) := by
  change future s _ (fun i => routeOf k (draw k (a i)).1) = _
  funext r
  simp only [future,checkFrom,Function.comp_def,completed,drawSite _ _ 44 le_rfl]

def tickets (A : Fin n → Finset (Core k)) (i : Fin n) := batchOf (onCore k (A i))

theorem ticketSum (A : Fin n → Finset (Core k)) (F : (Fin n → Core k) → ℚ) :
    (∑ a ∈ Fintype.piFinset A, F a) / (Fintype.card (Fin n → Core k) : ℚ) =
    (∑ a ∈ Fintype.piFinset (tickets A), F (drawAll k (Fin n) a).1) /
      (Fintype.card (Bucket n) : ℚ) := by
  let f := fun a : Fin n → Core k => if a ∈ Fintype.piFinset A then F a else 0
  have eq : avg (fun a : Bucket n => f (drawAll k (Fin n) a).1) = avg f := by
    let : Nonempty (Strip (Fin n)) := ⟨fun i _ => ⟨0,(Paths.limits i.val).1⟩⟩
    rw [avgCongr (drawAll k (Fin n)),avgProd (A:=Fin n → Core k)]
    simp only [Equiv.apply_symm_apply,avgConst]
  have mem (a : Bucket n) : (drawAll k (Fin n) a).1 ∈ Fintype.piFinset A ↔
      a ∈ Fintype.piFinset (tickets A) := by
    simp only [Fintype.mem_piFinset,tickets,batchOf,mem_filter,mem_univ,true_and,onCore]
    rfl
  simpa only [avg,f,mem,← sum_filter,filter_mem_eq_inter,univ_inter] using eq.symm
#print axioms futureTicket
#print axioms ticketSum
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
