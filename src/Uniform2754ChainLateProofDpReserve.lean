import Uniform2754ChainLateProofDpMinimum

/-! Reserve the fee from each nonterminal visit for a later return. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j)

def selected (i : Fin n) (t : ℕ) := i ∈ cheapest k x y z t

def terminalPart (t : ℕ) (i : Fin n) :=
  if t+1 < finish z i then (1:ℚ) else datedFee k x y z (selected k x y z) t i

def returnPart (t : ℕ) (i : Fin n) :=
  if t+1 < finish z i then datedFee k x y z (selected k x y z) t i else (1:ℚ)

theorem fee_parts (t : ℕ) :
    (∏ i, terminalPart k x y z t i) * (∏ i, returnPart k x y z t i) = daily k x y z t := by
  rw [←prod_mul_distrib]
  unfold daily optionPrice
  apply prod_congr rfl
  intro i _
  unfold terminalPart returnPart
  split <;> simp only [one_mul,mul_one] <;> rfl

theorem return_fee {s : Finset (Fin n)} (h : realizes k x y p z s)
    {i : Fin n} {t : ℕ} (m : seen z i (t+1)) (lt : t+1 < finish z i) :
    returnPart k x y z t i = rawFactor k x (y i) j (t+1) := by
  have no : ¬selected k x y z i t := by
    intro g
    have e := waive_last h ((mem_filter.mp (cheapest_mem k x y z t)).2.2 i g)
    omega
  rw [returnPart,if_pos lt,datedFee,if_pos ⟨m,no⟩]

theorem terminal_cost (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (p : Profile) :
    cost k p x y z ≤ (∏ d ∈ range (j+1), ∏ i, terminalPart k x y z d i) *
      ∑ A ∈ maskSet k p x y z, rankPrice j A := by
  rw [mul_sum]
  apply fiber_le hn hj (fun _ => ∏ d ∈ range (j+1), ∏ i, terminalPart k x y z d i)
  intro A u a h
  have pay (d : ℕ) := (mem_filter.mp (cheapest_mem k x y z d)).2
  refine waive_at (w:=selected k x y z) long h.1.choose_spec
    (fun i t m => waive_swap hj u ((pay t).2 i m))
    (fun _ _ t m l => card_le_one.mp (pay t).1 _ m _ l) _ ?_ ?_
  · intro t i
    unfold terminalPart datedFee rawFactor
    split_ifs <;> norm_num
  · intro t i last m no
    have top := (h.2.1.2.2 i).2.1
    rw [terminalPart,if_neg (by omega),datedFee,if_pos ⟨m,no⟩]
    exact (swapFactor k x (y i) u.2 (fun c => u.1 c i) _ hj (by omega)).symm

theorem reserved_cost (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (p : Profile) :
    cost k p x y z * (∏ d ∈ range (j+1), ∏ i, returnPart k x y z d i) ≤
      (∏ d ∈ range (j+1), daily k x y z d) *
        ∑ A ∈ maskSet k p x y z, rankPrice j A := by
  have nn (t : ℕ) (i : Fin n) : 0 ≤ returnPart k x y z t i := by
    unfold returnPart datedFee rawFactor
    split_ifs <;> norm_num
  refine le_trans (mul_le_mul_of_nonneg_right (terminal_cost k x y z hn long hj p)
    (prod_nonneg fun t _ => prod_nonneg fun i _ => nn t i)) ?_
  rw [mul_right_comm,←prod_mul_distrib]
  simp_rw [fee_parts]
  exact le_rfl

#print axioms return_fee
#print axioms reserved_cost
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
