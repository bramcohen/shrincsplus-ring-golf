import Uniform2754OutsideTripleMandatoryPair
import Uniform2754OutsideTripleRepairIID
import Uniform2754OutsideTripleTwoCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
open Contacts Batch Finset Tensor
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem repaired (k : Fin 3) (t : ℕ) (ht : t≤19) {n : ℕ} (hn : n≤28) :
    occurrenceCost (failAt t) k n ≤ 678/1000000 * (Load.unitCap k * guardOnly n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pureGuard k n) (by norm_num : (0:ℚ) ≤ 678/1000000))
  have b (r : Ticket) : (avg fun a : Bucket n => Masks.ind (failAt t k n a r)) ≤
      678/1000000 * avg (fun a : Bucket n => Masks.ind (guardEvent k n a r)) := by
    have H := Repair.withTerminal k r ht hn (fun z => Masks.ind (serves k r z))
      (fun _ => ite_nonneg zero_le_one le_rfl)
    unfold Repair.mass at H
    simp_rw [serves_iff] at H
    unfold avg
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine le_trans ?_ H
    apply sum_le_sum
    intro a _
    by_cases e : Repair.repair t k n a r <;> simp [failAt,Masks.ind,e]
  have h := avgMono b
  rw [avgTimes (678/1000000:ℚ),Paired.swapAvg,Paired.swapAvg (fun r a => Masks.ind (guardEvent k n a r))] at h
  rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
    (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),mul_left_comm (678/1000000:ℚ)]
  exact mul_le_mul_of_nonneg_left h (Load.capPos _)

def combined (n : ℕ) : ℚ := 678/1000000 + 678/1000000 +
  (n.descFactorial 1:ℚ)*(∏ _ : Fin 1, (4/2048^2*(2050/2048):ℚ)) +
  (n.descFactorial 2:ℚ)*(∏ _ : Fin 2, (2/2048*(2050/2048):ℚ))

theorem priced (k : Fin 3) {n : ℕ} (hn : n ≤ 28) :
    occurrenceCost regularHit k n ≤ combined n * (Load.unitCap k * guardOnly n) := by
  have rep := coverPrice (n:=n) k (fun r (_:Fin 1) (x:Ticket) => parent k r 7 x ∧ parent k r 19 x)
    (fun _ => 4/2048^2*(2050/2048)) repeated (by intro; norm_num) (fun r _ z => pairRate k r z)
    (by
      intro a r h
      obtain ⟨g,i,v⟩ := h
      exact ⟨g,⟨fun _=>i,fun _ _ _=>Subsingleton.elim _ _⟩, fun _=>v⟩)
  have sep := coverPrice (n:=n) k (demand k) (fun (_:Fin 2) => 2/2048*(2050/2048))
    separate (by intro; norm_num)
    (by
      intro r i z
      unfold demand
      split
      · exact parentRate k r 7 (Or.inl rfl) z
      exact parentRate k r 19 (Or.inr rfl) z)
    (fun _ _ h => h)
  exact (cut k n).trans ((add_le_add (add_le_add (add_le_add
    (repaired k 7 (by decide) hn) (repaired k 19 (by decide) hn)) rep) sep).trans_eq
    (by unfold combined; ring))

#print axioms priced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
