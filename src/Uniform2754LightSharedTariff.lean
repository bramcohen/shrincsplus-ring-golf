import Uniform2754LightTableDot

/-! UNTESTED. Certify the joined fees at the advanced window. Reuse
the same bound for every width, split and first-payment flag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

abbrev JoinedTable := Bool → Fin 4 → Window → ℕ → ℕ → ℕ

def JoinedBound (q : ℕ) (A : JoinedTable) (inc : Bool) (z : Window) : Prop :=
  ∀ (d : Fin 4) (s : ℕ), s ≤ z.k → ∀ k < 16, d ∈ LightMaskList.maskOf k →
    evalJoinedCached gridUnit q d z s (LightMaskList.maskOf k)
      (Partial.due inc d (LightMaskList.maskOf k)).card ≤ A inc d z s k

def sharedTariffAt (A : JoinedTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window)
    (E L : ℕ) (d : Fin 4) :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  _root_.Uniform2754.LightCost.sumTo (fun s =>
    _root_.Uniform2754.LightCost.sumTo (fun k =>
      let m := LightMaskList.maskOf k
      let due := Partial.due inc d m
      if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
        lanePay (WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m)
          (fun _ => A inc d z s k)
      else 0) 16) (populationSize w.k H + 1)

theorem sharedTariffAt_bound (A : JoinedTable) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (ok : JoinedBound q A inc (WideFinal.advance w E L)) (d : Fin 4) :
    evalTariffAt gridUnit i q inc fst w E L d ≤ sharedTariffAt A i q inc fst w E L d := by
  simp only [evalTariffAt, sharedTariffAt, lightSumTo_eq, lanePay_eq]
  refine sum_le_sum fun s hs => sum_le_sum fun k hk => ?_
  split
  · rename_i h
    exact Nat.mul_le_mul_left _ (ok d s (Nat.le_of_lt_succ (mem_range.mp hs)) k
      (mem_range.mp hk) h.1)
  · exact le_rfl

def sharedPrice (A : JoinedTable) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let f := sharedTariffAt A i q inc fst w E L
  (f 0 + f 1 + f 2 + f 3) * (4096*23120)^(q-w.k-w.x-(E+L))

theorem tableBound_of_shared (A : JoinedTable) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (T : ℕ → ℕ)
    (cache : ∀ n, w.k+w.x+n ≤ q → JoinedBound q A inc (WideFinal.advance w n 0))
    (rows : ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      sharedPrice A i q inc fst w (x%(q+1)) (x/(q+1)) ≤ T x) :
    TableBound i q inc fst w T := by
  intro x hx active nz
  refine le_trans ?_ (rows x hx active nz)
  let E := x%(q+1)
  let L := x/(q+1)
  have ok := cache (E+L) (by unfold E L; omega)
  have eq : WideFinal.advance w (E+L) 0 = WideFinal.advance w E L := by
    simp [WideFinal.advance, Nat.add_assoc]
  rw [eq] at ok
  have h := sharedTariffAt_bound A i q inc fst w E L ok
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (h 0) (h 1)) (h 2)) (h 3))

#print axioms tableBound_of_shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
