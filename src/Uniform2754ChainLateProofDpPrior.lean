import Uniform2754ChainLateProofDpShape
import Uniform2754ChainLateProofDpSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable {t : ℕ} {b : Node n j} {coarse : Bool} {a : Schedule n j}
    {x : Ticket} {y : Bucket n} {z : Trace n j}

def prior (b : Node n j) (l t : ℕ) :=
  historySet b.cell.trace l t ∪ b.live ∪ pairSet b.pair

def groups (b : Node n j) (t : ℕ) :=
  poolSet (prior b (lowerDate j t) t) (b.live ∪ pairSet b.pair)

theorem history_prefix {z' : Trace n j} (past : ∀ u : Fin (j+1), u.val < t → z u = z' u)
    (l : ℕ) : historySet z l t = historySet z' l t := by
  ext i
  simp only [historySet,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨d,a,c,m⟩
    exact ⟨d,a,c,by rw [←past d c]; exact m⟩
  · rintro ⟨d,a,c,m⟩
    exact ⟨d,a,c,by rw [past d c]; exact m⟩

variable (desc : describes k coarse t b x y a z) (eq : encode k x y a = z)
    (past : ∀ u : Fin (j+1), u.val < t → z u = b.cell.trace u)
include desc eq past

theorem prior_eq (l : ℕ) : prior b l t = counted k x y a l t := by
  rw [prior,counted,eq,history_prefix past,desc.2.1,pair_set_eq desc.2.2.1]

theorem groups_eq : groups b t = poolsAt k x y a t := by
  rw [groups,poolsAt,prior_eq k desc eq past,occupied,desc.2.1,pair_set_eq desc.2.2.1]

#print axioms groups_eq
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
