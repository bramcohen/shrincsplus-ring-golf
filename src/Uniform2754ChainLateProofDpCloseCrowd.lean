import Uniform2754ChainLateProofDpTerminalSum
import Uniform2754ChainLateProofDpTerminalState
import Uniform2754ChainLateProofDpLastContract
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

theorem close_crowd (long : 12 ≤ j) (hj : j < 44) (coarse : Bool)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ A : ℕ → Finset (Fin n), (∀ t > j, A t = ∅) → Prices j A price)
    (V : ℕ → Hist → ℚ) (nn : ∀ h, 0 ≤ V j h)
    (last : V j = finalOp j price p.recent p.high p.mid) (b : Node n j) :
    Contracts k p (compatible k p coarse) V j b := by
  refine last_contract k p _ (fun _ h => (Nat.not_succ_le_self _ h).elim) V b ?_
  change (∑ d ∈ crowd k p coarse b, sampleFee k j d * carryAt k j b d * atomMass d) ≤ _
  simp only [capacity,le_refl,if_true]
  by_cases empty : crowd k p coarse b = ∅
  · rw [empty,sum_empty]
    exact mul_nonneg (mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)) (nn _)
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr empty
  refine (terminal_sum k p coarse b long hj e he).trans (le_of_eq ?_)
  obtain ⟨u,a,h,desc⟩ := (mem_filter.mp he).2.2 le_rfl
  obtain ⟨⟨s,real⟩,plan,z,A⟩ := h
  have prices := hp e.2.2.2 (paid_off k p (d:=e) (mem_filter.mp he).1)
  rw [←z] at real
  rw [←A] at prices
  rw [desc.1,last,←A,schedule_final plan long real coarse prices]

#print axioms close_crowd
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
