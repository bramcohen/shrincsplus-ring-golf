import Uniform2754OrderedGapExpRowEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



variable {α : Type}

def bins (n : ℕ) (S : Finset α) (idx v : α → ℕ) (d : ℕ) :=
  ∑ i ∈ S, if min n (idx i) = d then v i else 0

def chargeBins (n b : ℕ) (v : ℕ → ℕ) (D : ℕ → ℚ) :=
  ∑ d ∈ range (n+1), ((v d:ℚ)/2^b) * D d

theorem bins_charge (n b : ℕ) (S : Finset α) (idx v : α → ℕ) (D : ℕ → ℚ) :
    chargeBins n b (bins n S idx v) D =
    ∑ i ∈ S, ((v i:ℚ)/2^b) * D (min n (idx i)) := by
  simp only [chargeBins,bins,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_div,sum_mul,
    ite_div,zero_div,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [sum_ite_eq,show min n (idx i) < n+1 by omega]

def carried (n : ℕ) (v : ℕ → ℕ) (d : ℕ) :=
  ∑ t ∈ range (n+1), bins n (range (n+1)) (fun r => t+r) (Replay.propagate n (v t)) d

theorem carried_bound (n : ℕ) (v : ℕ → ℕ) (D : ℕ → ℚ) (pos : ∀ r, 0 ≤ D r) (F : Prices) :
    reserve n v F (growth n D) ≤ chargeBins n 226 (carried n v) D := by
  refine le_trans (reserve_bound (fun _ _ => propagate_ok n _) D pos F) (le_of_eq ?_)
  simp only [chargeBins,carried,Nat.cast_sum,sum_div,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  exact (bins_charge n 226 _ (fun r => t+r) (Replay.propagate n (v t)) D).symm

theorem bins_add (n b : ℕ) (v w : ℕ → ℕ) (D : ℕ → ℚ) :
    chargeBins n b v D + chargeBins n b w D = chargeBins n b (fun j => v j + w j) D := by
  simp only [chargeBins,Nat.cast_add,add_div,add_mul,sum_add_distrib]

theorem next_reserve (n : ℕ) (f s : ℕ → ℕ) (F : Prices) (D : ℕ → ℚ) (pos : ∀ r, 0 ≤ D r) :
    chargeBins n 226 f D + chargeBins n 231 s D ≤
      reserve n (fun j => Replay.update (f j) (s j)) F D := by
  unfold chargeBins reserve
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (update_ok _ _) (pos _)

#print axioms carried_bound
#print axioms next_reserve

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
