import Uniform2754LightTicketWord

/-! UNTESTED. Shift zero selects the ordinary front. Positive shifts
only need the contiguous range used by the group maximum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open _root_.Uniform2754.Small.Packed (limb)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
namespace FeeArrays

namespace TicketWord

def frontStream (q : ℕ) (d : Fin 4) (k b μ : ℕ) (big : Bool) (n : ℕ) :=
  let m := LightMaskList.maskOf k
  if μ = 0 then BatchMenu.front n q d (q-b) m big
  else BatchMenu.ShiftWords.front μ n q d (q-b) m big

abbrev Front := Fin 4 → ℕ → ℕ → ℕ → Rows

def frontTable (q : ℕ) (inc : Bool) (Z : Front) : FrontRows :=
  fun d k b big n j =>
    let r := duePop inc d k
    let atShift := fun μ => decode (Z d k b μ) 0 big n j
    if r = 0 then atShift 0 else
      FitMenu.peak (fun t => atShift (r+t)) (min r (q-b-r)+1)

def FrontOK (q : ℕ) (inc : Bool) (Z : Front) : Prop :=
  ∀ (d : Fin 4) k b, k < 16 → d ∈ LightMaskList.maskOf k → b ≤ q →
    let r := duePop inc d k
    ∀ t ≤ min r (q-b-r), ∀ big n, n ≤ b → (big = false → n ≤ 12) →
      (Z d k b (r+t) big n).Valid (frontStream q d k b (r+t) big n) n

private theorem peak_congr (f g : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, f i = g i) :
    FitMenu.peak f N = FitMenu.peak g N := by
  apply le_antisymm
  · apply (FitMenu.peak_le _ _ _).mpr
    intro i hi
    rw [h i hi]
    exact (FitMenu.peak_le g N _).mp le_rfl i hi
  · apply (FitMenu.peak_le _ _ _).mpr
    intro i hi
    rw [← h i hi]
    exact (FitMenu.peak_le f N _).mp le_rfl i hi

theorem FrontOK.covers_all {q : ℕ} {inc : Bool} {Z : Front} (ok : FrontOK q inc Z)
    (d : Fin 4) (k b : ℕ) (hk : k < 16) (hd : d ∈ LightMaskList.maskOf k) (hb : b ≤ q) :
    FeeArrays.Covers (frontTable q inc Z d k b)
      (front q d b (LightMaskList.maskOf k) (duePop inc d k)) 0 b := by
  intro big n j _ hn hj small
  have row := ok d k b hk hd hb
  simp only [frontTable, front]
  by_cases hr : duePop inc d k = 0
  · rw [if_pos hr, if_pos hr]
    have h := row 0 (Nat.zero_le _) big n hn small
    simp only [hr, Nat.add_zero] at h
    exact h.read (BatchMenu.frontOk n q d (q-b) (LightMaskList.maskOf k) big)
      0 j (Nat.zero_le _) hj
  · rw [if_neg hr, if_neg hr]
    refine peak_congr _ _ _ fun t ht => ?_
    have h := row t (by omega) big n hn small
    have pos : duePop inc d k+t ≠ 0 := by omega
    simp only [frontStream, if_neg pos] at h
    exact h.read (BatchMenu.ShiftWords.frontOk (duePop inc d k+t) n q d (q-b)
      (LightMaskList.maskOf k) big) 0 j (Nat.zero_le _) hj

def computeFront (q : ℕ) : Front :=
  fun d k b μ big n => compute (frontStream q d k b μ big n) n

theorem computeFront_ok (q : ℕ) (inc : Bool) : FrontOK q inc (computeFront q) := by
  simp only [FrontOK]
  intro d k b _ _ _ t _ big n _ _
  exact compute_valid (frontStream q d k b (duePop inc d k+t) big n) n

#print axioms FrontOK.covers_all
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
