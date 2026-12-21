import Uniform2754OrderedDebitLedger
import Uniform2754HighEndpointFine

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000


variable (proj : Selector) (dropped : Omission)

def extra (k : Fin 3) (n j : ℕ) (m : Fin 9) : ℚ :=
  if Link.Cell k (n-1) j m ∧ ¬ proj k n j m then exceptions dropped k n j m else 0

def augmented (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (k : Fin 3) (n j : ℕ) (m : Fin 9) := p k n j m + extra proj dropped k n j m

theorem extra_none (k : Fin 3) (n j : ℕ) (m : Fin 9) (off : j < 26 ∨ 36 ≤ j) :
    extra proj dropped k n j m = 0 := by
  refine if_neg ?_
  rintro ⟨⟨⟨_,_,_⟩ | ⟨_,_,_⟩,_⟩,_⟩ <;> omega

theorem early_eq (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) (k : Fin 3) (n : ℕ) :
    startBill k n (augmented proj dropped p k n) = startBill k n (p k n) := by
  unfold startBill
  apply sum_congr rfl
  intro j _
  split
  · rename_i hj
    simp only [augmented,extra_none proj dropped k n j.val _ (Or.inl hj),add_zero]
  rfl

theorem part_eq (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) (k : Fin 3) (n a b : ℕ)
    (hb : b ≤ 44) (gap : ℕ → ℚ) :
    partBill a b (augmented proj dropped p k n) gap =
    partBill a b (p k n) gap + ∑ j ∈ Ico a b, ∑ m, extra proj dropped k n j m := by
  have days : (range 44).filter (fun j => a ≤ j ∧ j < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  unfold partBill
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then
      (∑ m,augmented proj dropped p k n j m) + (if j < 34 then gap j else 0) else 0) 44,
    Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then
      (∑ m,p k n j m) + (if j < 34 then gap j else 0) else 0) 44,
    ← sum_filter,← sum_filter,days,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [augmented,sum_add_distrib]
  ring

theorem late_eq (k : Fin 3) (n : ℕ) :
    (∑ j ∈ Ico 32 44, ∑ m, extra proj dropped k n j m) =
      ∑ j ∈ Ico 32 36, ∑ m, extra proj dropped k n j m := by
  symm
  refine sum_subset (fun i hi => ?_) ?_
  · have := mem_Ico.mp hi
    exact mem_Ico.mpr (by omega)
  intro i hi h
  have := mem_Ico.mp hi
  rw [mem_Ico] at h
  exact sum_eq_zero fun m _ => extra_none proj dropped k n i m (by omega)

def extraPart (k : Fin 3) (i a b : ℕ) :=
  ∑ j ∈ Ico a b, ∑ m, extra proj dropped k (i+1) j m

def increase :=
  ∑ k : Fin 3, ∑ i ∈ range 98,
    ((if AtBy fineDest k i then weightBy fineDest k i * extraPart proj dropped k i 26 32 else 0) +
     (if AtBy HighSource.dest k i then
        weightBy HighSource.dest k i *
          extraPart proj dropped k i 32 36 else 0))

theorem program_eq (G : Fin 3 → ℕ → ℕ) (p pF : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ) :
    programFine G (augmented proj dropped p) (augmented proj dropped pF) last lastF =
      programFine G p pF last lastF + increase proj dropped := by
  unfold programFine programBy increase
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [early_eq,part_eq _ _ _ _ _ 26 32 (by decide),part_eq _ _ _ _ _ 32 44 (by decide),late_eq]
  unfold extraPart
  split_ifs <;> ring

#print axioms program_eq
#print axioms early_eq
#print axioms part_eq
#print axioms late_eq
end
end Uniform2754.PriceBridge.OrderedReserve
