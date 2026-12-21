import Uniform2754ChainLateProofDpBoxSum
import Uniform2754ChainLateProofDpCarry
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

theorem sample_cover {K : Type} (hj : j < 44)
    (nodes : ℕ → K → Finset (Sample n j)) (cap : ℕ → K → ℚ)
    (carry : ℕ → K → Sample n j → ℚ) (one : ∀ t b d, 1 ≤ carry t b d)
    (endAt : ∀ b d, carry (j+1) b d = 1)
    (leaf : ∀ b, (∑ d ∈ nodes (j+1) b, atomMass d) ≤ cap (j+1) b)
    (step : ∀ t < j+1, ∀ b, ∃ B : Finset (K × ℚ),
      (∀ c ∈ B, 0 ≤ c.2) ∧
      (∀ d ∈ nodes t b, ∃ c ∈ B, d ∈ nodes (t+1) c.1 ∧
        sampleFee k t d * carry t b d ≤ c.2 * carry (t+1) c.1 d) ∧
      (∑ c ∈ B, c.2 * cap (t+1) c.1) ≤ cap t b)
    (roots : Finset K) (start : ∀ d ∈ samples k p n j, ∃ b ∈ roots, d ∈ nodes 0 b) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤ ∑ b ∈ roots, cap 0 b := by
  rw [sample_sum k p hj]
  let pay := CensusDp.suffix (j+1) (sampleFee k) (atomMass (n:=n) (j:=j)) 0
  have pos (d : Sample n j) : 0 ≤ pay d :=
    mul_nonneg (prod_nonneg fun _ _ => sample_nn k _ d) (atom_nn d)
  refine (sum_cover _ roots (nodes 0) pay (fun _ => pay) (fun _ _ d _ => pos d) ?_).trans ?_
  · intro d hd
    obtain ⟨b,hb,m⟩ := start d hd
    exact ⟨b,hb,m,le_rfl⟩
  · exact sum_le_sum fun b _ => carry_cover _ _ _ nodes cap carry atom_nn
      (fun t _ d => sample_nn k t d) one endAt leaf step 0 (Nat.zero_le _) b

#print axioms sample_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
