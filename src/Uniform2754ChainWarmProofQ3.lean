import Uniform2754ChainWarmProofBulkFronts
import Uniform2754ChainWarmProofBulkRears
import Uniform2754ChainWarmProofQ3Data
import Uniform2754ChainWarmProofQ3Sweep0
import Uniform2754ChainWarmProofQ3Sweep1
import Uniform2754ChainWarmProofQ3Sweep2
import Uniform2754ChainWarmProofQ3Panel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)
open Wide.History2754.Draws
noncomputable section
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
section
namespace Bulk
theorem initialCheck : ∀ i, localStart i := by
  unfold localStart
  decide +kernel

theorem billQ3 : finalInvoice ≤ 147525 / 10^9 := by decide +kernel
end Bulk
end

section
section
namespace Bulk
theorem passedMiddleE : ∀ t : Fin 1, ∀ l : Fin 4,
    max 0 (fallback 3 26 l.val (majorant (A3 (Event.width 0)) (t.val+4) l.val) (cutoffQ3 0 (t.val+4))) ≤
    cutoffQ3 0 ((t.val+4)+1) l.val := by decide +kernel
end Bulk
end

section
namespace Bulk
theorem passedMiddleD : ∀ t : Fin 1, ∀ l : Fin 4,
    max 0 (fallback 3 26 l.val (majorant (A3 (Event.width 0)) (t.val+2) l.val) (cutoffQ3 0 (t.val+2))) ≤
    cutoffQ3 0 ((t.val+2)+1) l.val := by decide +kernel
end Bulk
end

section
namespace Bulk
theorem passedMiddleC : ∀ t : Fin 1, ∀ l : Fin 4,
    max 0 (fallback 3 26 l.val (majorant (A3 (Event.width 0)) (t.val+1) l.val) (cutoffQ3 0 (t.val+1))) ≤
    cutoffQ3 0 ((t.val+1)+1) l.val := by decide +kernel
end Bulk
end

section
namespace Bulk
theorem passedMiddleB : ∀ t : Fin 1, ∀ l : Fin 4,
    max 0 (fallback 3 26 l.val (majorant (A3 (Event.width 0)) (t.val+3) l.val) (cutoffQ3 0 (t.val+3))) ≤
    cutoffQ3 0 ((t.val+3)+1) l.val := by decide +kernel
end Bulk
end

section
namespace Bulk
theorem passedMiddleA : ∀ t : Fin 1, ∀ l : Fin 4,
    max 0 (fallback 3 26 l.val (majorant (A3 (Event.width 0)) (t.val+0) l.val) (cutoffQ3 0 (t.val+0))) ≤
    cutoffQ3 0 ((t.val+0)+1) l.val := by decide +kernel
end Bulk
end

namespace Bulk
theorem widthFree (i : Fin 3) (p : ℕ) (hp : p<5) (l : ℕ) :
    majorant (A3 (Event.width i)) p l = majorant (A3 (Event.width 0)) p l := by
  have z : index p ≠ 1 := by
    intro h
    have eq := congrArg Fin.val h
    simp [index] at eq
    omega
  funext n j
  simp [majorant,A3,lanes,shelf,z]

theorem sharedColumn (i : Fin 3) (p : ℕ) (hp : p≤5) :
    cutoffQ3 i p = cutoffQ3 0 p := by
  funext l
  rcases l with _|⟨_|⟨_|⟨_|l⟩⟩⟩ <;> fin_cases i <;> interval_cases p <;> rfl

theorem allRolls : ∀ i,localSweep i := by
  intro i p
  by_cases h : p.val < 5
  · intro l
    rw [widthFree i p.val h,sharedColumn i p.val (by omega),sharedColumn i (p.val+1) (by omega)]
    fin_cases p
    · exact passedMiddleA 0 l
    · exact passedMiddleC 0 l
    · exact passedMiddleD 0 l
    · exact passedMiddleB 0 l
    · exact passedMiddleE 0 l
    all_goals simp at h
  have z : p=5 ∨ p=6 := by omega
  fin_cases i <;> rcases z with rfl|rfl
  · exact passedSweep0 0
  · exact passedSweep0 1
  · exact passedSweep1 0
  · exact passedSweep1 1
  · exact passedSweep2 0
  · exact passedSweep2 1
end Bulk
end

section
namespace Bulk
theorem panel11 : ∀ f : Fin 4, tail 1 1 (f.val+1) ≤ panel 1 1 (f.val+1) := by decide +kernel
end Bulk
end

section
namespace Bulk
theorem panel10 : ∀ f : Fin 4, tail 1 0 (f.val+1) ≤ panel 1 0 (f.val+1) := by decide +kernel
end Bulk
end

section
namespace Bulk
theorem panel00 : ∀ f : Fin 4, tail 0 0 (f.val+1) ≤ panel 0 0 (f.val+1) := by decide +kernel
end Bulk
end

section
section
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
end Bulk
end

namespace Bulk

theorem panelChecks : PanelChecks := by
  intro c hc v hv f lf hf
  let x : Fin 4 := ⟨f-1,by omega⟩
  have fx : f = x.val+1 := by dsimp [x]; omega
  rw [fx]
  by_cases h : 1 < c
  · have z : tail c v (x.val+1) = 0 := by
      unfold tail banded lift scan
      have e : ∀ n, 1 < c+n := fun _ => by omega
      simp only [if_pos (e _),mul_zero,sum_const_zero]
    rw [z]
    interval_cases c <;> simp [panel]
  interval_cases c
  · have : v = 0 := by omega
    subst v
    exact panel00 x
  interval_cases v
  · exact panel10 x
  · exact panel11 x
end Bulk
end

namespace Bulk
theorem checkedQ3 :
    localCharge (2^500) 2 poolPolicy ≤ 147525/10^9 :=
  (pooledInvoice ⟨frontMenu,backMenu⟩ panelChecks initialCheck allRolls).trans billQ3

theorem loadThree : Tight.Witness (2^500) 2 (147525/10^9) :=
  ⟨poolPolicy, checkedQ3⟩

/-- One checked price and 25 provisional per-load replay ceilings. -/
def groupedCaps (i : Fin 28) :=
  (([0, 0, 147525, 99116, 1428583, 11642463, 64108579, 262781595, 853598639, 2256415781, 5125425506, 10292532129, 18271833635, 29414166232, 41678218098, 52980290719, 62166914690, 71785742773, 76795994329, 81614858944, 82970191792, 79276542692, 68465056577, 62246217211, 57576617040, 45316471310, 48051140652, 34196414445] : List ℕ).getD i.val 0 : ℚ) / 10^9

theorem groupedTotal : ∑ i, groupedCaps i = 931674851055 / 10^9 := by decide +kernel

theorem afterThree (now : Current) {E : LossDeck} (due : Due guide E)
    (delta : Fin 28 → ℚ) (zero : ∀ i : Fin 28,i.val+1 ≤ 3 → delta i = 0)
    (ok : ∀ i : Fin 28, 4 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i)) :
    (∑ i : Fin 26,retainedAt i) ≤ 931674851055/10^9 + (∑ i,delta i) + dutyPrice E + 123/1000 := by
  have full : ∀ i : Fin 28, 3 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i) := by
    intro i hi
    by_cases c : i.val+1 ≤ 3
    · rw [zero i c,add_zero]
      have z : i=2 := by apply Fin.ext;change i.val=2;omega
      subst i
      exact loadThree
    exact ok i (by omega)
  obtain ⟨keep,h⟩ := glue (y:=fun i => groupedCaps i + delta i) full
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine (sharedInvoice now hu (covers hu keep) due).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [total,←groupedTotal,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases c : i.val+1 ≤ 2
  · simp only [charge,planRate,if_pos c,mul_zero,sum_const_zero,zero_mul,zero i (by omega),add_zero]
    unfold groupedCaps
    positivity
  exact h i (by omega)
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
