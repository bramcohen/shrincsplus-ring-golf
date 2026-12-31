import Uniform2754OutsideTripleInteriorBill
import Uniform2754OutsideTripleResidualSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}
def interiorMean (k : Fin 3) (n : ℕ) (G : Ticket → ℚ) :=
 Load.unitCap k * avg G / (Fintype.card (Bucket n):ℚ)
theorem interiorSwap (t : ℕ) (k : Fin 3) (n : ℕ) :
  occurrenceCost (rest t) k n = interiorMean k n
   (fun r => mass (fun _ => 1) (fun a => rest t k n a r)) := by
 simp only [occurrenceCost,interiorMean,avg,mass,Masks.ind,←mul_sum,←sum_div]
 rw [sum_comm]
private theorem interiorPush {G : Ticket → ℚ} {w : ℚ}
  (h : ∀ r, mass (fun _ => 1) (fun a => rest t k n a r) ≤ w * G r) :
  occurrenceCost (rest t) k n ≤ w * interiorMean k n G := by
 rw [interiorSwap,interiorMean,interiorMean]
 rw [← mul_div_assoc,mul_left_comm]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
 unfold avg
 rw [←mul_div_assoc,mul_sum]
 exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)
theorem interiorTiny (ht : t ≤ 34) (hn : n < 4) (k : Fin 3) :
  occurrenceCost (rest t) k n ≤ 0 := by
 suffices occurrenceCost (rest t) k n ≤ 0 * interiorMean k n (fun _ => 1) by simpa
 apply interiorPush
 intro r
 let P : InteriorBudget k t r (fun _ : Bucket n => 1) (fun _ _ => (n:ℚ)) :=
  { C := fun _ => ∑ _ : Bucket n, (1:ℚ)
    base := by
     intro S L ok
     apply sum_le_sum
     intro a _
     split <;> norm_num
    row := by
     intro S L ok e he
     rw [sum_const,nsmul_eq_mul]
     apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => zero_le_one))
     exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S) }
 let T : InteriorTable n (fun _ _ => (n:ℚ)) :=
  { price := fun _ _ _ => 0
    nn := by simp
    close := by intros;omega
    step := by simp }
 exact (interiorBill P T ht (by omega) (fun _ => zero_le_one)).trans (by simp [T])
#print axioms interiorTiny
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
