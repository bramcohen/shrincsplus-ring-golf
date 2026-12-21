import Uniform2754OrderedNumerators
import Uniform2754ChainRepairPhysicalPiece

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired Return.OrbitBill
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def population (n : ℕ) := denominator n * Fintype.card Ticket

def Fits (n : ℕ) (counts : Ticket → ℕ) (R : ℚ) : Prop :=
  ((∑ y, counts y : ℕ) : ℚ) ≤ R * (population n : ℚ)

theorem mean_eq (n : ℕ) (counts : Ticket → ℕ) :
    avg (fun y => (counts y : ℚ) / denominator n) =
      ((∑ y, counts y : ℕ) : ℚ) / population n := by
  unfold avg population
  rw [← sum_div, Nat.cast_mul, Nat.cast_sum]
  ring

theorem Fits.mean {n : ℕ} {counts : Ticket → ℕ} {R : ℚ} (h : Fits n counts R) :
    avg (fun y => (counts y : ℚ) / denominator n) ≤ R := by
  rw [mean_eq]
  have pos : 0 < population n := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  exact (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr h

theorem average (k : Fin 3) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44) (R : ℚ)
    (h : Fits (e+1) (numerator k j m.val e) R) :
    avg (charge k e j m hi) ≤ R := by
  have eq : charge k e j m hi =
      fun y => (numerator k j m.val e y : ℚ) / denominator (e+1) :=
    funext (charge_eq k j m e hi)
  rw [eq]
  exact h.mean

theorem shortPiece (k : Fin 3) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44)
    (hm : m.val < 8) (R : ℚ) (h : Fits (e+1) (numerator k j m.val e) R) :
    OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k (e+1) j m ≤ Load.unitCap k * R :=
  (shortClass k (e+1) j _ (span_le j) hi m hm).trans
    (mul_le_mul_of_nonneg_left (average k j m e hi R h) (Load.capPos k))

#print axioms average
#print axioms shortPiece
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
