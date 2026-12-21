import Uniform2754OrderedPartialRoles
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

variable {g : ℕ} {H : Ticket → Prop}
theorem spliceActual (v0 : Ranks I) (i : I) (U : I → Finset Ticket) (sel : U i = batchOf H)
    (free : Exposed k (p.val+1+g) H)
    (small : p.val < s) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : ∀ y ∈ U i, (firstFrame k x p.val).atSite g
      ((Event.path k y).site (p.val+1+g)) (1024+size g))
    :
    (∑ a ∈ Fintype.piFinset U, avg (required s B (Event.path k x) (Event.path k ∘ a) v0)) *
       (U i).card ≤ (∑ a ∈ Fintype.piFinset (padSet U i), avg (required s B (Event.path k x)
          (fun j => ticketRoles k x p g i j (a j)) (duplicate i v0))) := by
  let t := p.val+1+g
  let out := (firstFrame k x p.val).turnBit false
  let F := fun a : Option I → Ticket => avg (required s B (Event.path k x)
     (fun j => ticketRoles k x p g i j (a j)) (duplicate i v0))
  have closed : ∀ z ∈ U i ×ˢ U i, twins t out z ∈ U i ×ˢ U i := by
    rw [sel];exact twinsMem out free
  have q := padSum U i (twins t out) closed (twinsSelf out (by unfold t;omega)) F
  change _ ≤ ∑ a ∈ Fintype.piFinset (padSet U i), F a
  rw [← q,sum_product,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have le := physicalMean (B:=B) (P:=Event.path k ∘ a) v0 i (a i,y) u small pre
    (start (a i) (Fintype.mem_piFinset.mp ha i)) rfl
  rw [splitAsRoles (k:=k) (x:=x) (p:=p) (g:=g) i (a,y)] at le
  exact le
#print axioms spliceActual


end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
