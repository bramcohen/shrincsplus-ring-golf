import Uniform2754LightGapPrice
import Uniform2754LightBankLoad

/-! UNTESTED. The abstract table uses the exact gap. Only the
numeric cell mirror reads endpoints, so the rest of the retained
proof needs no additional table witness. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
open Reentry.Partial Reentry.Partial.Flex WideFinal
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)

namespace BankLoad

def gapCells (A : BankLoad) (upper : ℕ → ℕ) (q : ℕ) (h : Bool) (i : Fin 3) : CellMirrors :=
  { A.cells q h i with fee := fun d b s k p y D g =>
      (A.bank h d b s k p y D).interpolate gridUnit q b s p D (A.cut g) g (upper g) }

def gapLoad (A : BankLoad) (upper : ℕ → ℕ) (t : Fin 28) : FittedLoad :=
  let q := t.val+1
  ⟨A.cuts, CellMirrors.common (A.gapCells upper q false) A.depth q false true,
    fun h w => CellMirrors.common (A.gapCells upper q h) A.depth q h false w * 3999, A.bases⟩

theorem Valid.gapCells_ok {A : BankLoad} {q : ℕ} (ok : A.Valid q)
    (upper : ℕ → ℕ) (hu : ∀ g, g ≤ upper g) (h fst : Bool) (i : Fin 3) :
    (A.gapCells upper q h i).Valid (FeeArrays.table (A.bank h) gridUnit q id) i q h fst := by
  have old := ok.cells_ok h fst i
  refine ⟨old.cold, old.lanes, old.weight, ?_⟩
  intro d b s hs k hk hd p y D g hp hy fit
  have room : p+D ≤ b := by omega
  have row := ok.fees h d b s hs k hk hd p y D hp hy room
  rw [FeeArrays.table_eq (A.bank h) gridUnit q id d b s k hk, FeeArrays.indexed,
    row.fee_eq hs room]
  exact (row.interpolate_bounds hs room gridUnit (A.cut g) g (upper g) (ok.cut g) (hu g)).1

theorem Valid.gap_unpacked {A : BankLoad} {t : Fin 28} (ok : A.Valid (t.val+1))
    (upper : ℕ → ℕ) (hu : ∀ g, g ≤ upper g)
    (pos : ∀ i, ∀ j ≤ 6, FitMenu.Positive (A.bases i j))
    (saved : t.val ≤ 18 → A.cuts = settingsAt t)
    (flight : 19 ≤ t.val → Reuse.Check grid A.cuts t) :
    (A.gapLoad upper t).Unpacked t := by
  have hq : t.val+1 ≤ 28 := by omega
  have fees := fun h => (ok.fees h).bound gridUnit id (fun _ => le_rfl)
  refine ⟨?_, ?_, pos, saved, flight⟩
  · exact CellMirrors.first_direct A.depth _ hq _ (A.gapCells upper _ false)
      (fees false) (ok.gapCells_ok upper hu false true)
  · exact CellMirrors.terminal_direct A.depth _ hq _ (A.gapCells upper _) fees
      (fun h => ok.gapCells_ok upper hu h false)

#print axioms Valid.gap_unpacked
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
