import Uniform2754ChainWarmProof
import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

/-- Per-load planning ceilings in billionths of a raw millionth. -/
def targets : List ℕ := [0, 0, 2476, 99116, 1428580, 11642354, 64101955, 262739420, 853355435, 2254830658, 5109484087, 10245856401, 18012468913, 29411566250, 41671283479, 52965173265, 62112486936, 71743981987, 76606533288, 80771553681, 80787674260, 79193427868, 68129150930, 61538337930, 56432025036, 42763707997, 45593919278, 33559149054]
def cap (i : Fin 28) : ℚ := (targets.getD i.val 0 : ℚ)/10^9

theorem capSum : (∑ i,cap i) = 920095980634/10^9 := by decide +kernel
theorem priced : (∑ i,cap i) ≤ 920097/1000 := by rw [capSum]; norm_num

abbrev Policy := Fin 3 → ℕ → Fin 4 → ℕ → Marked → Bool

def scheduled (unit : ℕ) (keep : Policy) : Plans := fun i n d =>
  canonical (Event.width i) 26 n d (lanes shelf unit (Event.width i))
    (finalLane HistU16B8N1.catalogue unit) sharedRaw.expand (keep i n d)

theorem covers {unit : ℕ} (hu : 0 < unit) (keep : Policy) :
    Checks (scheduled unit keep) unit
      (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) := by
  intro i n _ hi d
  have hw : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  exact canonicalReady _ _ _ _ _ _ _ _ hw (ledger allRanks HistU16B8N1.checked hu _ _ hi)

def charge (W : Plans) (i : Fin 28) :=
  (∑ k,Load.commonPrice k i * planRate W k i) * 10^6

theorem total (W : Plans) :
    tableCost (planRate W) * 10^6 = ∑ i,charge W i := by
  unfold charge tableCost
  rw [←sum_mul,sum_comm]

theorem perLoad {W : Plans} (ok : ∀ i : Fin 28, 3 ≤ i.val+1 → charge W i ≤ cap i) :
    tableCost (planRate W) * 10^6 ≤ 920097/1000 := by
  rw [total]
  refine le_trans (sum_le_sum ?_) priced
  intro i _
  by_cases hi : i.val+1 ≤ 2
  · simp only [charge,planRate,if_pos hi,mul_zero,sum_const_zero,zero_mul]
    unfold cap
    positivity
  exact ok i (by omega)

theorem invoice [Fact _root_.Uniform2754.WarmReplay] (now : Current) {unit : ℕ} (hu : 0<unit) (keep : Policy)
    (ok : ∀ i : Fin 28, 3 ≤ i.val+1 → charge (scheduled unit keep) i ≤ cap i)
    {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤ 920097/1000 + dutyPrice E + 123/1000 :=
  (sharedInvoice now hu (covers hu keep) due).trans
    (add_le_add (add_le_add (perLoad ok) le_rfl) le_rfl)
#print axioms invoice
