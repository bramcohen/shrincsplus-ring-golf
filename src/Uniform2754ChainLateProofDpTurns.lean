import Uniform2754ChainLateProofDpConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n t : ℕ} {k : Fin 3}

def fixedTurn (P : Ticket → Prop) (t : ℕ) (b : Bool) (v : Ticket) :=
  P v ∧ Event.turn v t = b

theorem prefix_half (P : Ticket → Prop) (x : Ticket) (ht : t < 46)
    (eq : P = pathPrefix k x t) (b : Bool) :
    probability (fixedTurn P t b) = probability P * (1/2) := by
  subst P
  have h := bitAfter (prefix_exposed (k:=k) x ht.le) ht ((Event.path k x).site t)
    (fun _ m => m t le_rfl)
  have e := splitTurn (pathPrefix k x t) t b
  unfold fixedTurn
  exact le_antisymm (h b) (by linarith only [e,h (!b)])

def fixLanes (Y : Fin n → Ticket → Prop) (t : ℕ) (C : Finset (Fin n))
    (b : Fin n → Bool) (i : Fin n) :=
  if i ∈ C then fixedTurn (Y i) t (b i) else Y i

theorem lanes_half (Y : Fin n → Ticket → Prop) (y : Bucket n) (ht : t < 46)
    (C : Finset (Fin n)) (eq : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (b : Fin n → Bool) :
    (∏ i, probability (fixLanes Y t C b i)) =
      (∏ i, probability (Y i)) * (1/2)^C.card := by
  have each (i : Fin n) : probability (fixLanes Y t C b i) =
      probability (Y i) * (if i ∈ C then 1/2 else 1) := by
    by_cases m : i ∈ C
    · rw [fixLanes,if_pos m,if_pos m,prefix_half _ _ ht (eq i m)]
    · simp [fixLanes,m]
  simp_rw [each]
  rw [prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

#print axioms lanes_half
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
