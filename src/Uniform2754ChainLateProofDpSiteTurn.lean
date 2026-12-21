import Uniform2754ChainLateProofDpStable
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

variable {t : ℕ} {H : Ticket → Prop}

def atSite (H : Ticket → Prop) (t : ℕ) (s : Site) (x : Ticket) :=
  H x ∧ (Event.path k x).site t = s

theorem stable_site (h : stableAt k t H) (s : Site) : stableAt k t (atSite k H t s) :=
  fun _ _ m e => ⟨h _ _ m.1 e,(e t le_rfl).trans m.2⟩

theorem stable_exposed (h : stableAt k t H) (ht : t ≤ 46) : Exposed k t H := by
  intro a ha l x b m
  apply h x _ m
  intro i hi
  exact Wide.start k x a b (by omega : i ≤ a) (by omega)

theorem site_turn_le (h : stableAt k t H) (ht : t < 46) (s : Site) (c : Bool)
    (debit : ℚ) (pos : 0 < debit) (r : ℚ)
    (bound : probability (atSite k H t s) / debit ≤ probability H * r) :
    probability (fixedTurn (atSite k H t s) t c) / debit ≤ probability H * (r/2) := by
  have half := bitAfter (stable_exposed k (stable_site k h s) ht.le) ht s (fun _ m => m.2) c
  refine (div_le_div_of_nonneg_right half pos.le).trans ?_
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℚ) ≤ 1/2)).trans_eq (by ring)

#print axioms site_turn_le
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
