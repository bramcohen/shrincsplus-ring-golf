import Uniform2752TerminalTrace
import Uniform2752TerminalThree

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths Paired Paired.Duty.RefinedGate
open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 1200000

def pairStep (u b q : ℕ) (F : CountFee) : CountFee := fun h k =>
  if k ≤ q then
    let first := countRun u b q F h (peakWindow q k (min 1 (q-k)))
    if q ≤ k+1 then first else
      max first (countRun u b q F h (peakWindow q k (min 2 (q-k))))
  else 0

def pairTrace (u q : ℕ) (F : CountFee) : Counter
  | 0 => F
  | m+1 => pairStep u (6-m) q (pairTrace u q F m)

theorem pair_at (u b q : ℕ) (F : CountFee) (h : Bool) (k : ℕ) (hk : k ≤ q) :
    pairStep u b q F h k =
      max (countRun u b q F h (peakWindow q k (min 1 (q-k))))
          (countRun u b q F h (peakWindow q k (min 2 (q-k)))) := by
  simp only [pairStep, if_pos hk]
  split
  · rw [show min 1 (q-k) = min 2 (q-k) by omega, max_self]
  · rfl

theorem pair_matrix (u b q : ℕ) (F : CountFee) (h : Bool) (k : ℕ) (hk : k ≤ q) :
    pairStep u b q F h k =
      max (∑ t ∈ exits q, rateRow u b q h (peakWindow q k (min 1 (q-k))) t * F t.1 t.2)
          (∑ t ∈ exits q, rateRow u b q h (peakWindow q k (min 2 (q-k))) t * F t.1 t.2) := by
  rw [pair_at u b q F h k hk, countRun_rateRow, countRun_rateRow]

theorem pair_iff (u b q : ℕ) (F G : CountFee) (hu : 2 ≤ u) :
    TaggedCount u b q F G ↔ ∀ h k, pairStep u b q F h k ≤ G h k := by
  rw [tagged_two u b q F G (three_hs u b hu)]
  constructor
  · intro ok h k
    by_cases hk : k ≤ q
    · rw [pair_at u b q F h k hk]
      exact ok k hk h
    · simp [pairStep, hk]
  · intro ok k hk h
    rw [← pair_at u b q F h k hk]
    exact ok h k

theorem pairStep_eq (u b q : ℕ) (F : CountFee) (hu : 2 ≤ u) :
    pairStep u b q F = menuApply u b q F := by
  have le := (pair_iff u b q F (menuApply u b q F) hu).mp
    ((menu_iff u b q F _).mpr (fun _ _ => le_rfl))
  have ge := (menu_iff u b q F (pairStep u b q F)).mp
    ((pair_iff u b q F _ hu).mpr (fun _ _ => le_rfl))
  exact funext fun h => funext fun k => le_antisymm (le h k) (ge h k)

theorem pairTrace_eq (u q : ℕ) (F : CountFee) (hu : 2 ≤ u) :
    pairTrace u q F = menuTrace u q F := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [pairTrace, menuTrace, ih, pairStep_eq u _ q _ hu]

theorem pair_width {t : Fin 28} {H : Thresholds} {i : Fin 3}
    {W : Counter} {P : Marked → ℕ} {v : Fin 8 → ℕ}
    (ok : TaggedOK.WidthBound t H i W P v) :
    TaggedOK.WidthBound t H i
      (pairTrace (Event.width i) (t.val+1) (W 0)) P v := by
  have hu : 2 ≤ Event.width i := by fin_cases i <;> decide
  rw [pairTrace_eq _ _ _ hu]
  exact trace_width ok

#print axioms pair_at
#print axioms pair_matrix
#print axioms pair_iff
#print axioms pairStep_eq
#print axioms pairTrace_eq
#print axioms pair_width

end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
