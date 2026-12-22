import Uniform2754LightTriangleCore

/-! UNTESTED. An upper fee table may be shared across windows.
Only the part reachable inside the two triangles needs certification. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

abbrev FeeTable := Fin 4 → Finset (Fin 4) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def FeeTableBound (R q : ℕ) (inc : Bool) (T : FeeTable) : Prop :=
  ∀ (d : Fin 4) (m : Finset (Fin 4)), d ∈ m → ∀ b s, s+b ≤ q → ∀ p y D gap, p ≤ 25 → y ≤ p → gap+p+D ≤ b →
    coreFee R q d m (Partial.due inc d m).card b s p y D gap ≤ T d m b s p y D gap

def tableKernel (T : FeeTable) (d : Fin 4) (m : Finset (Fin 4)) (b s A : ℕ)
    (hot quiet : ℕ → ℕ → ℕ) (i j : ℕ) :=
  triangleKernel A hot quiet
    (fun p t bit D _ => T d m b s p (if bit then t else t-1) D (b-A-i-j)) i j

theorem coreKernel_le_table (R q : ℕ) (inc : Bool) (T : FeeTable) (ok : FeeTableBound R q inc T)
    (d : Fin 4) (m : Finset (Fin 4)) (hd : d ∈ m) (b s A : ℕ)
    (hot quiet : ℕ → ℕ → ℕ) (i j : ℕ) (hs : s+b ≤ q) (hi : i ≤ 25) (fit : i+j+A ≤ b) :
    coreKernel R q d m (Partial.due inc d m).card b s A hot quiet i j ≤
      tableKernel T d m b s A hot quiet i j := by
  unfold coreKernel tableKernel triangleKernel
  refine sum_le_sum fun t ht => sum_le_sum fun k hk => ?_
  rw [mem_range] at ht hk
  have step (y : ℕ) (hy : y ≤ i+t) := ok d m hd b s hs (i+t) y (j+k) (b-A-i-j)
    (by omega) hy (by omega)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (step (t-1) (by omega)))
    (Nat.mul_le_mul_left _ (step t (by omega)))

def tableJ (T : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (d : Fin 4) (ii jj : ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  ∑ s ∈ range (z.k+1), ∑ k ∈ range 16,
    let m := LightMaskList.maskOf k
    let due := Partial.due inc d m
    if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
      WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m *
        tableKernel T d m (q-z.k) s z.x
          (hotRows q d z 0 0) (quietRows q d z 0 0) ii jj
    else 0

theorem triangleJ_le_table (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (T : FeeTable) (ok : FeeTableBound R q inc T) (w : Window) (E L : ℕ) (d : Fin 4)
    (a j : ℕ) (active : (WideFinal.advance w E L).k ≤ q)
    (ha : a ≤ 25) (fit : a+j+w.x ≤ q-(WideFinal.advance w E L).k) :
    triangleJ R i q inc fst w E L d a j ≤ tableJ T i q inc fst w E L d a j := by
  rw [triangleJ_core R i q inc fst w E L d a j active fit]
  simp only [coreJ, tableJ]
  refine sum_le_sum fun s hs => sum_le_sum fun k _ => ?_
  have h : s + (q-(WideFinal.advance w E L).k) ≤ q := by
    rw [mem_range] at hs
    omega
  split
  · rename_i cond
    exact Nat.mul_le_mul_left _ (coreKernel_le_table R q inc T ok d (LightMaskList.maskOf k)
      cond.1 _ s (WideFinal.advance w E L).x _ _ a j h ha fit)
  · exact le_rfl

#print axioms triangleJ_le_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
