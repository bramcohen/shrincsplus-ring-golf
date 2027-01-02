import HeavyRouteSweep2752
import HeavyLaneLinear2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

open Packed Fourth.Batch40
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

def atDegree (h d : ℕ) (F : ℕ → ℕ) : ℚ := digit (sweep h F) (d-1)

theorem constant_le {h d : ℕ} (hh : h ≤ 9) (lo : 0 < d) (hi : d ≤ 45) :
    ((templates h d).card : ℚ) ≤ atDegree h d (fun _ => 1) := by
  have a := sweep_le (F := fun _ => 1) (h := h) ⟨hh,fun _ _ => by decide⟩ d lo hi
  simp only [sum_const,nsmul_eq_mul,mul_one] at a
  exact Nat.cast_le.mpr a

theorem weighted_le {h d : ℕ} {F : ℕ → ℕ} (ok : fits h F) (lo : 0 < d) (hi : d ≤ 45)
    (D : ℚ) (pos : 0 < D) (f : ℕ → ℚ) (e : ∀ i, f i = (F i : ℚ) / D) :
    ∑ g ∈ templates h d, f (generation g) ≤ atDegree h d F / D := by
  simp_rw [e]
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sweep_le ok d lo hi)) pos.le

def expFee (i : ℕ) : ℕ := 2^i

theorem exp_ok {h : ℕ} (hh : h ≤ 9) : fits h expFee :=
  ⟨hh,fun i hi => Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 9 by omega)⟩

theorem height {p : Fin 44} (hp : 36 ≤ p.val) : span p.val ≤ 9 := by
  unfold span
  omega

theorem last_length {h d : ℕ} {g : List Tile} (lo : 0 < d) (hg : g ∈ templates h d) :
    g.length = d :=
  (lastRoute (min_le_left ..) lo (List.mem_toFinset.mp hg)).1

theorem end_eq (p : Fin 44) (i : ℕ) : endRate p i = (expFee i : ℚ) / 2^(44-(p.val+1)) := by
  rw [endRate,expFee,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add]
  congr 1
  omega

#print axioms constant_le
#print axioms weighted_le
#print axioms exp_ok
#print axioms height
#print axioms last_length
#print axioms end_eq
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
