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

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

/-- Polynomial-free coefficient expansion for the terminal fallback calculation. -/
def fusedCell (q : ℕ) (L I R J : ℕ → ℕ → ℕ) (F G : ℕ → ℕ → ℚ) (i : ℕ) :=
  ∑ d ∈ range (q+1), ∑ h ∈ range (d+1),
    ∑ e ∈ range (q+1), ∑ j ∈ range (e+1),
      if i = I d h + J e j then (F d h * L d h) * (G e j * R e j) else 0

theorem fusedEq (q : ℕ) (L I R J : ℕ → ℕ → ℕ) (F G : ℕ → ℕ → ℚ) (i : ℕ) :
    ((feature q L I F)*(feature q R J G)).coeff i = fusedCell q L I R J F G i := by
  simp only [feature, fusedCell, sum_mul]
  simp only [mul_sum, finsetSum_coeff]
  iterate 4
    apply sum_congr rfl
    intro a _
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add,coeff_C_mul_X_pow]

theorem terminalCell (B : Raw) (q : ℕ) (d : Fin 4) (count lim : ℕ)
    (m w : Mask) (b : Region) (s r i : ℕ) :
    ((B.expand.P q d count m b r) * (B.expand.T q d lim w b s r)).coeff i =
      fusedCell q (leftWeight b r) (fun u j => (q+1)*u+(j-r))
        (rightWeight b s r) (fun e j => (q+1)*(e-s-r)+j)
        (B.F q d count m b.high) (B.G q (lateClass w lim) w b.high s) i :=
  fusedEq .. 

#print axioms terminalCell

theorem smallCell (B : Raw) {q : ℕ} (hq : q ≤ 12) (d : Fin 4) (count lim : ℕ)
    (m w : Mask) (b : Region) (s r i : ℕ) (hb : b ≠ .short) :
    ((B.expand.P q d count m b r) * (B.expand.T q d lim w b s r)).coeff i = 0 := by
  rw [terminalCell]
  unfold fusedCell
  iterate 4
    apply sum_eq_zero
    intro a ha
    rw [mem_range] at ha
  rename_i u hu h hh v hv
  cases b with
  | short => contradiction
  | early =>
    have e : ∀ d ≤ q, ∀ j, leftWeight .early r d j = 0 := by
      intro d hd j
      simp [leftWeight,Region.left,show ¬12<d by omega]
    simp [e u (by omega)]
  | late =>
    have e : ∀ u ≤ q, ∀ j, rightWeight .late s r u j = 0 := by
      intro u hu j
      simp [rightWeight,Region.right,show ¬12<u by omega]
    simp [e v (by omega)]

#print axioms smallCell

/-- For a small load there is only one nonzero region, and no cap on late activations. -/
theorem smallRough (B : Raw) {q : ℕ} (hq : q ≤ 12) (d : Fin 4)
    (count v n j : ℕ) (h : v+n ≤ 5) (m w : Mask) :
    rough B.expand q d count v n j m w =
      ∑ s ∈ range (count-v+1), ∑ r ∈ range (q+1),
        ∑ a ∈ range (q-(count+n)+1), ∑ y ∈ range (q+1),
          |fusedCell q (leftWeight .short r) (fun u k => (q+1)*u+(k-r))
            (rightWeight .short s r) (fun e k => (q+1)*(e-s-r)+k)
            (B.F q d count m false) (B.G q (lateClass w (v+n)) w false s) ((q+1)*a+y)| *
              PhysicalSum.ChainRim.broadCost s (count-v) (q-j) j (q-(count+n)) a y := by
  unfold rough
  simp only [if_pos h]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · simp only [terminalCell]
    rfl
  intro b _ hb
  simp only [smallCell B hq d count (v+n) m w b _ _ _ hb, abs_zero,zero_mul,sum_const_zero]

#print axioms smallRough
