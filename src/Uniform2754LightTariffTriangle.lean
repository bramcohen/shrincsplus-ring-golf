import Uniform2754LightLaneSupport
import Uniform2754LightTariffTranspose

/-! UNTESTED. The triangular dot, with the original positive-entry
fee tick and no support assumptions on the population weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

def triangleJ (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (d : Fin 4) (ii jj : ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  ∑ s ∈ range (z.k+1), ∑ k ∈ range 16,
    let m := LightMaskList.maskOf k
    let due := Partial.due inc d m
    if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
      WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m *
        triangleKernel z.x (hotRows q d z 0 0) (quietRows q d z 0 0)
          (feeUpper R q d m due.card (q-z.k) s z.x) ii jj
    else 0

theorem tariffJ_triangle (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window)
    (E L : ℕ) (d : Fin 4) (ii jj : ℕ) (hq : q ≤ 28) (hi : ii ≤ 25)
    (fit : ii+jj+w.x ≤ q-(WideFinal.advance w E L).k) :
    tariffJ R i q inc fst w E L d ii jj = triangleJ R i q inc fst w E L d ii jj := by
  let z := WideFinal.advance w E L
  have size : z.x ≤ 28 := by change w.x ≤ 28; omega
  have hk := hotKernel_triangle (q-z.k) z.x (hotRows q d z 0 0) (quietRows q d z 0 0)
  have eq (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) :=
    hk fee (fun t k ht out => hotRows_zero hq d z t k size (by omega) out) ii jj hi fit
  dsimp only [z] at eq
  simp only [tariffJ, triangleJ, lightSumTo_eq, evalJoinedFee_eq, eq] <;> rfl

theorem coldDot_triangle (q : ℕ) (d : Fin 4) (z : Window) (hq : q ≤ 28)
    (J K : ℕ → ℕ → ℕ) (same : ∀ i j, i ≤ 25 → i+j+z.x ≤ q-z.k → J i j = K i j)
    (active : z.x ≤ q-z.k) :
    (∑ i ∈ range (min 25 (q-z.k)+1), ∑ j ∈ range (q-z.k+1),
      coldRows q d z 0 0 i j * J i j) =
    ∑ i ∈ range (min 25 (q-z.k-z.x)+1), ∑ j ∈ range (q-z.k-z.x-i+1),
      coldRows q d z 0 0 i j * K i j := by
  let M := q-z.k-z.x
  let f := fun i j => coldRows q d z 0 0 i j * J i j
  have cut :
      (∑ i ∈ range (min 25 M+1), ∑ j ∈ range (q-z.k+1), f i j) =
      ∑ i ∈ range (min 25 (q-z.k)+1), ∑ j ∈ range (q-z.k+1), f i j := by
    refine sum_subset (range_mono (by unfold M; omega)) ?_
    intro i hi ho
    simp only [mem_range, M] at hi ho
    refine sum_eq_zero fun j _ => ?_
    unfold f
    rw [coldRows_zero hq d z i j (by omega) (by omega), zero_mul]
  refine cut.symm.trans (sum_congr rfl fun i hi => ?_)
  simp only [mem_range, M] at hi
  have inner : (∑ j ∈ range (q-z.k-z.x-i+1), f i j) =
      ∑ j ∈ range (q-z.k+1), f i j := by
    refine sum_subset (range_mono (by omega)) ?_
    intro j _ hj
    rw [mem_range] at hj
    unfold f
    rw [coldRows_zero hq d z i j (by omega) (by omega), zero_mul]
  refine inner.symm.trans (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hj
  exact congrArg (coldRows q d z 0 0 i j * ·) (same i j (by omega) (by omega))

theorem evalTariffAt_triangle (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (d : Fin 4) (hq : q ≤ 28) (active : w.k+w.x+E+L ≤ q) :
    evalTariffAt R i q inc fst w E L d =
      let z := WideFinal.advance w E L
      ∑ a ∈ range (min 25 (q-z.k-z.x)+1), ∑ j ∈ range (q-z.k-z.x-a+1),
        coldRows q d z 0 0 a j * triangleJ R i q inc fst w E L d a j := by
  rw [evalTariffAt_transpose]
  exact coldDot_triangle q d (WideFinal.advance w E L) hq
    (tariffJ R i q inc fst w E L d) (triangleJ R i q inc fst w E L d)
    (fun a j ha hj => tariffJ_triangle R i q inc fst w E L d a j hq ha hj)
    (by change w.x ≤ q-(w.k+E+L); omega)

#print axioms evalTariffAt_triangle
#print axioms coldDot_triangle
#print axioms tariffJ_triangle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
