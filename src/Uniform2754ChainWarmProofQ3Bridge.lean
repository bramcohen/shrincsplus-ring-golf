import Uniform2754ChainWarmProofQ3Data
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

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk

def PanelChecks :=
  ∀ c ≤ 3, ∀ v ≤ c, ∀ f, 1 ≤ f → f ≤ 4 → tail c v f ≤ panel c v f

theorem startBound (menus : MenuChecks) (panels : PanelChecks)
    (u : ℕ) (d : Fin 4) (l : ℕ) (hl : l ≤ 3) :
    Tight.roughCost sharedRaw.expand 3 26 d (A3 u) D3 l ≤ startQ3 d l := by
  apply sum_le_sum
  intro m hm
  have size : 1 ≤ m.card ∧ m.card ≤ 4 := by
    have a : d ∈ m := (mem_filter.mp (mem_filter.mp hm).1).2
    exact ⟨Finset.card_pos.mpr ⟨d,a⟩,by simpa using card_le_univ m⟩
  apply bandMono (min_le_left ..)
  intro n hn
  rw [if_pos (show n<26 by omega)]
  apply sum_le_sum
  intro v hv
  rw [mem_range] at hv
  have same : ∀ t z, A3 u 7 m l n t v z = A3 16 7 m l n t v z := by
    intro t z
    simp [A3,lanes,shelf]
  simp_rw [same]
  have h := tailBound menus (c:=l+n) (v:=v) (by omega) (by omega) d m hm
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (h.trans (panels (l+n) (by omega) v (by omega) _ size.1 size.2))) (peakNN ..)

theorem rollBound (menus : MenuChecks) (panels : PanelChecks)
    (i : Fin 3) (init : localStart i) (roll : localSweep i) (d : Fin 4)
    (p : ℕ) (hp : p ≤ 7) :
    ∀ l ≤ 3,loose 26 3 d (A3 (Event.width i)) D3 sharedRaw.expand p l ≤ cutoffQ3 i p l := by
  induction p with
  | zero =>
    intro l hl
    rw [loose]
    exact (max_le_max le_rfl (startBound menus panels _ d l hl)).trans (init d ⟨l,by omega⟩)
  | succ p ih =>
    intro l hl
    rw [loose]
    refine le_trans ?_ (roll ⟨p,by omega⟩ ⟨l,by omega⟩)
    refine max_le_max le_rfl ?_
    apply bandMono (min_le_left ..)
    intro n hn
    simp only [if_pos (show n<26 by omega)]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact mul_le_mul_of_nonneg_left (ih (by omega) _ (by omega)) (peakNN ..)

def poolPolicy : Local := fun _ _ _ _ => false

theorem pooledInvoice (menus : MenuChecks) (panels : PanelChecks)
    (init : ∀ i,localStart i) (roll : ∀ i,localSweep i) :
    localCharge (2^500) 2 poolPolicy ≤ finalInvoice := by
  unfold localCharge charge finalInvoice
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  unfold planRate
  rw [if_neg (by decide)]
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos i)
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l hl
  rw [mem_range] at hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [scheduled,canonical,RowPlan.initial,RowPlan.read,poolPolicy,Bool.false_eq_true,↓reduceIte]
  split
  · exact le_rfl
  exact rollBound menus panels i (init i) (roll i) d 7 le_rfl l (by change l < 4 at hl;omega)

#print axioms pooledInvoice
