import HeavyJoint2752
import Uniform2754LatePrefixTariff

/-! FinalDate2752, joint mass step 1. Keep the rank tests intact.
Only the fee is gated by the center count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def centerOffer (k : Fin 3) (z : Key) (tr : Trace n j) : RouteQuote (Fin n) (Pat n) :=
  fun r u =>
    let q := offer k z.2 tr r u
    { q with fee := if q.label.C.card = z.1 then q.fee else 0 }

theorem center_nn (k : Fin 3) (z : Key) (tr : Trace n j) (r u) :
    0 ≤ (centerOffer k z tr r u).fee := by
  simp only [centerOffer]
  split
  · exact offer_nn k z.2 tr r u
  · exact le_rfl

theorem center_cover (k : Fin 3) (hn : 0 < n) (hj : j < 44) (z : Key) :
    mass k hn hj z ≤ traceTotal (univ : Finset (Trace n j)) (centerOffer k z) := by
  unfold mass part
  rw [← traceAverage]
  apply avgMono
  intro x
  rw [bucketSum]
  apply avgMono
  intro y
  apply traceBound _ univ (regionPat k hn hj x)
    (fun tr : Trace n j => (centerOffer k z tr x.1 (fun i => (y i).1)).label)
  · intro H m H' m' eq
    obtain ⟨m,hy⟩ := mem_filter.mp m
    obtain ⟨m',hy'⟩ := mem_filter.mp m'
    exact region_eq k hn hj x (mem_filter.mp m).1 (mem_filter.mp m').1 eq hy hy'
  · intro tr _
    apply mul_nonneg (center_nn k z tr _ _)
    unfold Masks.ind
    split <;> norm_num
  · intro H m
    obtain ⟨m,hy⟩ := mem_filter.mp m
    obtain ⟨mr,lab⟩ := mem_filter.mp m
    obtain ⟨b,_,gen⟩ := builtFrom k hn hj x mr
    have hp : regionLabel k hn hj x H = z.2 := congrArg Prod.snd lab
    rw [regionLabel_pat] at hp
    obtain ⟨tr,mem,eq,cost⟩ := offer_covers k n j z.2 x y b _ gen
      (by rw [(represents k hn hj x mr).1]; exact hy) hp
    refine ⟨tr,mem,eq,?_⟩
    have count : (offer k z.2 tr x.1 (fun i => (y i).1)).label.C.card = z.1 := by
      rw [eq,patOf_C_eq]
      exact congrArg Prod.fst lab
    simp only [TraceQuote.pay,centerOffer,if_pos count]
    exact cost

def centerTariff (k : Fin 3) (z : Key) : Tariff n j :=
  fun tr x y => (centerOffer k z tr x.1 (fun i => (y i).1)).price

theorem center_trace (k : Fin 3) (hn : 0 < n) (hj : j < 44) (z : Key) :
    mass k hn hj z ≤ avg (fun x => avg (fun y => ∑ tr : Trace n j, centerTariff k z tr x y)) := by
  refine (center_cover k hn hj z).trans_eq ?_
  exact trace_on_tickets _ _

#print axioms center_nn
#print axioms center_cover
#print axioms center_trace
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
