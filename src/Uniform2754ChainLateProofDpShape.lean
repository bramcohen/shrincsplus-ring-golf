import Uniform2754ChainLateProofDpCrowd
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

theorem pair_set_eq {a : Schedule n j} {t : ℕ} {q : Option (Bool → Fin n)}
    (h : pairMatches a t q) : pairSet q = pending a t := by
  ext i
  simp only [pairSet,pending,pendingAt,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨r,e,b,hi⟩
    obtain ⟨d,m,eq⟩ := (h r).mp e
    exact ⟨d,m,r,eq,b,hi⟩
  · rintro ⟨d,m,r,eq,b,hi⟩
    exact ⟨r,(h r).mpr ⟨d,m,eq⟩,b,hi⟩

structure Shape (t : ℕ) (b : Node n j) (x : Ticket) (y : Bucket n) : Prop where
  target : b.cell.target = pathPrefix k x t
  lanes : ∀ i ∈ b.live ∪ pairSet b.pair, b.cell.lane i = pathPrefix k (y i) t
  live : b.history.live = b.live.card
  pend : b.history.pending = b.pair.isSome
  pair : ∀ q, b.pair = some q → q false ≠ q true ∧ ∀ u, q u ∉ b.live

theorem shape_of_plan {coarse : Bool} {t : ℕ} {b : Node n j} {x : Ticket} {y : Bucket n}
    {a : Schedule n j} {z : Trace n j} (plan : admissibleStops k x y a (finish z))
    (desc : describes k coarse t b x y a z) : Shape k t b x y := by
  refine ⟨desc.2.2.2.1,?_,?_,?_,?_⟩
  · intro i hi
    rw [pair_set_eq desc.2.2.1] at hi
    rw [desc.2.2.2.2 i,if_pos hi]
  · rw [desc.1,desc.2.1]
    rfl
  · rw [desc.1]
    change decide (1 < (restart k x y a t).card) = _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,pending_iff plan]
    constructor
    · rintro ⟨d,m,q,eq⟩
      rw [(desc.2.2.1 q).mpr ⟨d,m,eq⟩]
      rfl
    · intro h
      obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨d,m,eq⟩ := (desc.2.2.1 q).mp e
      exact ⟨d,m,q,eq⟩
  · intro q h
    obtain ⟨d,m,eq⟩ := (desc.2.2.1 q).mp h
    obtain ⟨ne,on⟩ := pairRestart plan d eq
    refine ⟨ne,fun u => ?_⟩
    rw [desc.2.1,←m]
    exact (mem_filter.mp (on u).2).2.2

#print axioms shape_of_plan
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
