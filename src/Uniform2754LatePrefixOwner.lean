import Uniform2754LatePrefixBackward
import Uniform2754LatePrefixThin
import Uniform2754HighSourceScale

/-! The initial binomial law by conditioning on the exact set of
owner matches. The target ticket can be fixed throughout. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 16000
namespace Prefix

variable (k : Fin 3) (x : Ticket)

def matchSet (y : Fin n → Ticket) := univ.filter fun i => Event.owner k (y i) = Event.owner k x

def ownerLane (S : Finset (Fin n)) (i : Fin n) (y : Ticket) :=
  if i ∈ S then Event.owner k y = Event.owner k x else Event.owner k y ≠ Event.owner k x

theorem ownerExact (S : Finset (Fin n)) :
    (fun y => matchSet k x y = S) = history (ownerLane k x S) := by
  funext y
  apply propext
  simp only [matchSet,Finset.ext_iff,mem_filter,mem_univ,true_and,history,ownerLane]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

theorem ownerProb :
    probability (fun y => Event.owner k y = Event.owner k x) = 1 / (Event.width k : ℚ) := by
  unfold probability
  rw [ticketAxes k (fun u _ _ => Masks.ind (u = Event.owner k x))]
  simp only [avgConst]
  unfold avg
  rw [sum_eq_single_of_mem (Event.owner k x) (mem_univ _), Fintype.card_fin]
  · simp [Masks.ind]
  · intro i _ ne
    simp [Masks.ind,ne]

theorem matchProb (S : Finset (Fin n)) :
    probability (fun y => matchSet k x y = S) =
      ((Event.width k-1 : ℕ) : ℚ)^(n-S.card) / (Event.width k : ℚ)^n := by
  rw [ownerExact,historyProb,←prod_sdiff (subset_univ S)]
  have on : ∏ i ∈ S, probability (ownerLane k x S i) = (1 / (Event.width k : ℚ))^S.card := by
    rw [←prod_const]
    apply prod_congr rfl
    intro i hi
    have e : ownerLane k x S i = (fun y => Event.owner k y = Event.owner k x) := by
      funext y
      rw [ownerLane, if_pos hi]
    rw [e,ownerProb]
  have off : ∏ i ∈ univ \ S, probability (ownerLane k x S i) =
      (((Event.width k-1 : ℕ) : ℚ) / Event.width k)^(n-S.card) := by
    have size : (univ \ S).card = n-S.card := by simp [card_sdiff_of_subset]
    rw [←size,←prod_const]
    apply prod_congr rfl
    intro i hi
    have e : ownerLane k x S i = (fun y => Event.owner k y ≠ Event.owner k x) := by
      funext y
      rw [ownerLane, if_neg (mem_sdiff.mp hi).2]
    rw [e,offMean]
  have le : S.card ≤ n := by simpa using card_le_univ S
  rw [on, off, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one,
      ←pow_add,Nat.sub_add_cancel le]

def startState (c : ℕ) : State := ⟨c,c,false,0,0,{}⟩

theorem root_eq (j : ℕ) (f : State → ℚ) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset,
      probability (fun y => matchSet k x y = S) * f (startState S.card) =
    root ⟨Event.width k,n,j⟩ f := by
  simp_rw [matchProb]
  rw [countBySize _ (fun c => ((Event.width k-1 : ℕ) : ℚ)^(n-c) /
    (Event.width k : ℚ)^n * f (startState c)), card_univ,Fintype.card_fin]
  unfold root
  dsimp only
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro c _
  rw [nsmul_eq_mul]
  unfold startState
  ring

#print axioms root_eq
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
