import Uniform2754LightFirstChoice
import Uniform2754LightPairedBlock

/-! UNTESTED. The invoice only refers to the stored prices. Each
source tile may choose a different depth and evaluation strategy. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

theorem paidTile_congr (A B : TicketInputs) (h1 : A.first = B.first)
    (h2 : A.ordinary = B.ordinary) (h3 : A.wild = B.wild) (q : ℕ) (cache : Window → ℕ) (k x : ℕ) :
    A.paidTile q cache k x = B.paidTile q cache k x := by
  unfold TicketInputs.paidTile TicketInputs.firstCountAt
  rw [h1, h2, h3]

theorem upper_first (G : FittedLoad) (t : Fin 28) (last : Bool → Window → ℕ) :
    ((G.upperSources G.first last).inputs t).first = (G.inputs t).first := by
  simp only [FittedLoad.inputs, FittedLoad.upperSources, TicketInputs.ofGrid]

theorem upper_ordinary (G : FittedLoad) (t : Fin 28) (last : Bool → Window → ℕ) :
    ((G.upperSources G.first last).inputs t).ordinary = (G.inputs t).ordinary := by
  simp only [FittedLoad.inputs, FittedLoad.upperSources, TicketInputs.ofGrid]

theorem upper_wild (G : FittedLoad) (t : Fin 28) (last : Bool → Window → ℕ) :
    ((G.upperSources G.first last).inputs t).wild = (G.inputs t).wild := by
  simp only [FittedLoad.inputs, FittedLoad.upperSources, TicketInputs.ofGrid]

theorem paidTile_upper (G : FittedLoad) (t : Fin 28) (last : Bool → Window → ℕ)
    (cache : Window → ℕ) (k x : ℕ) :
    (((G.upperSources G.first last).inputs t).paidTile (t.val+1) cache k x) =
      ((G.inputs t).paidTile (t.val+1) cache k x) :=
  paidTile_congr _ _ (upper_first G t last) (upper_ordinary G t last) (upper_wild G t last) _ _ _ _

theorem block_of_paid_aux (A : BankLoad) (t : Fin 28) (lo : 3 ≤ t.val)
    (valid : (A.load t).Unpacked t) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, A.FirstChoice t first k x)
    (high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      A.priceTile t d (fun F => F.last h) (last h) k x = true)
    (cap : ℕ)
    (total : (((A.load t).upperSources first last).inputs t).total t ≤ cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  let F := (A.load t).upperSources (A.load t).first last
  have good : F.Unpacked t := valid.upper _ last (fun _ _ => le_rfl)
    (fun h => price_of_tiles A t (fun B => B.last h) (last h) (high h))
  have paid : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      (F.inputs t).paidTile (t.val+1) first k x = true :=
    fun k hk x hx =>
      (paidTile_upper (A.load t) t last first k x).trans (low k hk x hx).paid
  have le : (F.inputs t).total t ≤ (((A.load t).upperSources first last).inputs t).total t := by
    have h := TicketInputs.total_le_paid (F.inputs t) t first paid
    have e := congrArg (fun I : TicketInputs => I.total t)
      (inputs_upper_first (A.load t) t first last)
    exact h.trans (le_of_eq e)
  exact (localBudget_of_total (t := t) (cap := cap) (Nat.le_of_succ_le lo) good
    (le.trans total)).block

theorem block_of_paid_tiles (t : Fin 28) (lo : 3 ≤ t.val) (cuts : Thresholds)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (base : Fin 3 → ℕ → Menu) (first : Window → ℕ) (last : Bool → Window → ℕ)
    (low : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, (packedAt cuts 0 base t).FirstChoice t first k x)
    (high : ∀ h, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, ∃ d,
      (packedAt cuts 0 base t).priceTile t d (fun F => F.last h) (last h) k x = true)
    (cap : ℕ) (total : ((pricedLoad t cuts base first last).inputs t).total t ≤ cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  exact block_of_paid_aux (packedAt cuts 0 base t) t lo (packedAt_valid cuts 0 base t flight)
    first last low high cap total

#print axioms block_of_paid_tiles
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
