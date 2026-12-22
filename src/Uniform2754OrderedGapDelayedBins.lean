import Uniform2754OrderedGapExpTail
import Uniform2754OrderedGapTeam
import Uniform2754OrderedGapCarryBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {α : Type} (S : Finset α) (B : α → Team) (side : Team → Band)

def delayedBins (n u a : ℕ) :=
  let C := cells S (fun j => (side (B j)).size)
  let word := delayed C (fun j => stateDigit (side (B j.1)).packed j.2)
    (fun j => (side (B j.1)).atZ (B j.1).row j.2) (fun j => (B j.1).cutoff) n u a
  bins n (range (2*n+1)) id (Oriented.digit word 256)

def feasible (n : ℕ) :=
  (cells S (fun j => (side (B j)).size)).card ≤ 2^18 ∧
    ∀ j ∈ S, ∀ z < (side (B j)).size, recentCount ((side (B j)).atZ (B j).row z) ≤ n

theorem delayed_bins (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (h : feasible S B side n) (F : Prices) (D : ℕ → ℚ) (pos : ∀ r, 0 ≤ D r) :
    (∑ j ∈ S, (side (B j)).tailCost n u a (B j).cutoff (B j).row F D) ≤
      chargeBins n 226 (delayedBins S B side n u a) D := by
  unfold delayedBins
  dsimp only
  rw [bins_charge]
  let C := cells S (fun j => (side (B j)).size)
  have e := delayed_bound C (fun j => stateDigit (side (B j.1)).packed j.2)
    (fun j => (side (B j.1)).atZ (B j.1).row j.2) (fun j => (B j.1).cutoff) hu ha hn h.1
    (fun j _ => by
      rw [stateDigit,Replay.digit_limb]
      exact (Nat.mod_lt _ (by decide : 0 < 2^104)).le)
    (fun j hj => h.2 j.1 (mem_sigma.mp hj).1 j.2 (mem_range.mp (mem_sigma.mp hj).2)) D pos
  rw [show C = S.sigma (fun j => range (side (B j)).size) by rfl,sum_sigma,sum_div] at e
  simpa only [Band.tailCost,id_eq,mul_div_right_comm] using e

def skipBins (n u a : ℕ) (d : ℕ) :=
  ∑ j ∈ S, bins n (range (B j).cutoff)
    (fun r => (B j).row.k+r+(B j).row.x+(B j).row.y)
    (gross (B j).row.k ((B j).total n u a - (B j).sent n u a)) d

theorem skip_bins (n u a : ℕ) (D : ℕ → ℚ) :
    (∑ j ∈ S, lost n (B j).cutoff ((B j).total n u a - (B j).sent n u a) (B j).row D) =
      chargeBins n 231 (skipBins S B n u a) D := by
  simp only [chargeBins,skipBins,Nat.cast_sum,sum_div,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact (bins_charge n 231 (range (B j).cutoff)
    (fun r => (B j).row.k+r+(B j).row.x+(B j).row.y)
    (gross (B j).row.k ((B j).total n u a - (B j).sent n u a)) D).symm

#print axioms delayed_bins
#print axioms skip_bins

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
