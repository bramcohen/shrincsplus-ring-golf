import Uniform2754OrderedOuterSupport
import Uniform2754OrderedOuterOverlap
import Uniform2754OrderedPartialExpansion
import Alias29PinWord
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

namespace Outer
open Reentry.Partial
variable {I : Type} [DecidableEq I] {P : I → Path} {p : Fin 44} {g t : ℕ}

open PartialWord
variable [Fintype I] {N cert B : ℕ} {H : Ticket → Prop}
theorem spliceFunded (v0 : Ranks I) (i : I) (U : I → Finset Ticket) (sel : U i = batchOf H)
    (free : Exposed k (p.val+1+g) H)
    (short : 4*B ≤ p.val+4) (top : 4*B ≤ 36)
    (n : Fintype.card I ≤ N) (valid : Wave.valid N cert) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : ∀ y ∈ U i, (firstFrame k x p.val).atSite g
      ((Event.path k y).site (p.val+1+g)) (1024+size g))
    :
    (∑ a ∈ Fintype.piFinset U, avg (required (p.val+1) B (Event.path k x) (Event.path k ∘ a) v0)) *
       (U i).card ≤ (∑ a ∈ Fintype.piFinset (padSet U i), priced p.val B N cert (Event.path k x)
          (fun j => ticketRoles k x p g i j (a j)) (duplicate i v0)) := by
  let t := p.val+1+g
  let out := (firstFrame k x p.val).turnBit false
  let F := fun a : Option I → Ticket => priced p.val B N cert (Event.path k x)
     (fun j => ticketRoles k x p g i j (a j)) (duplicate i v0)
  have closed : ∀ z ∈ U i ×ˢ U i, twins t out z ∈ U i ×ˢ U i := by
    rw [sel];exact twinsMem out free
  have q := padSum U i (twins t out) closed (twinsSelf out (by unfold t;omega)) F
  change _ ≤ ∑ a ∈ Fintype.piFinset (padSet U i), F a
  rw [← q,sum_product,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have le := supported (P:=Event.path k ∘ a) i (a i,y) u
    (start (a i) (Fintype.mem_piFinset.mp ha i)) rfl pre short top n valid v0
  rw [splitAsRoles (k:=k) (x:=x) (p:=p) (g:=g) i (a,y)] at le
  exact le
#print axioms spliceFunded



end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
