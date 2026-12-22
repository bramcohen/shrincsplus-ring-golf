import Uniform2754LightTariffTriangle
import Uniform2754LightFeeCore

/-! UNTESTED. Each cold coordinate fixes the gap for the entire hot triangle.
The two branches share the core fee table with different rank indices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def coreKernel (R q : ℕ) (d : Fin 4) (m : Finset (Fin 4)) (r b s A : ℕ)
    (hot quiet : ℕ → ℕ → ℕ) (i j : ℕ) :=
  triangleKernel A hot quiet
    (fun p t bit D _ => coreFee R q d m r b s p (if bit then t else t-1) D (b-A-i-j)) i j

theorem triangleKernel_core (R q : ℕ) (d : Fin 4) (m : Finset (Fin 4)) (r b s A : ℕ)
    (hot quiet : ℕ → ℕ → ℕ) (i j : ℕ) (hs : s+b ≤ q) (fit : i+j+A ≤ b) :
    triangleKernel A hot quiet (feeUpper R q d m r b s A) i j =
      coreKernel R q d m r b s A hot quiet i j := by
  unfold coreKernel triangleKernel
  refine sum_congr rfl fun t ht => sum_congr rfl fun k hk => ?_
  rw [mem_range] at ht hk
  have eq (bit : Bool) := feeUpper_core (A := A) (p := i+t) (t := t) (D := j+k) (k := k)
    hs (by omega) (by omega) (by omega) (by omega) (by omega) R d m r bit
  simp only [eq, Nat.add_sub_cancel]

def coreJ (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (d : Fin 4) (ii jj : ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  ∑ s ∈ range (z.k+1), ∑ k ∈ range 16,
    let m := LightMaskList.maskOf k
    let due := Partial.due inc d m
    if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
      WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m *
        coreKernel R q d m due.card (q-z.k) s z.x
          (hotRows q d z 0 0) (quietRows q d z 0 0) ii jj
    else 0

theorem triangleJ_core (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (d : Fin 4) (a j : ℕ)
    (active : (WideFinal.advance w E L).k ≤ q)
    (fit : a+j+w.x ≤ q-(WideFinal.advance w E L).k) :
    triangleJ R i q inc fst w E L d a j = coreJ R i q inc fst w E L d a j := by
  unfold triangleJ coreJ
  refine sum_congr rfl fun s hs => sum_congr rfl fun k _ => ?_
  rw [mem_range] at hs
  have h : s + (q-(WideFinal.advance w E L).k) ≤ q := by omega
  have eq (m : Finset (Fin 4)) (r : ℕ) := triangleKernel_core R q d m r _ s (WideFinal.advance w E L).x
    (hotRows q d (WideFinal.advance w E L) 0 0) (quietRows q d (WideFinal.advance w E L) 0 0)
    a j h fit
  simp only [eq]

#print axioms triangleJ_core
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
