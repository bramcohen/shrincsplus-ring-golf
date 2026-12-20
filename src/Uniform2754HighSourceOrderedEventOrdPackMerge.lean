import Uniform2754HighSourceOrderedEventOrdPackClasses

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {α : Type} [Fintype α] (K : α → Quad) (m n : ℕ)

def packedBin (B d : ℕ) := merged K m n B / B^d % B

theorem merged_cap {D B : ℕ} (h : Fintype.card α * D^(m+n) < B)
    (hx : ∀ i, (K i).1 + (K i).2.1 ≤ D)
    (hu : ∀ i, (K i).2.2.1 + (K i).2.2.2 ≤ D) :
    merged K m n 1 < B := by
  rw [merged_eq]
  apply lt_of_le_of_lt _ h
  rw [←card_univ,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  rw [mul_one,mul_one,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (hx i) m) (Nat.pow_le_pow_left (hu i) n)

theorem merged_digit {B : ℕ} (hc : merged K m n 1 < B) (d : ℕ) (hd : d ≤ m+n) :
    packedBin K m n B d =
      ∑ i, paired m n (K i).1 (K i).2.1 (K i).2.2.1 (K i).2.2.2 d := by
  have he (b : ℕ) : merged K m n b =
      combined m n (fun i => (K i).1) (fun i => (K i).2.1)
        (fun i => (K i).2.2.1) (fun i => (K i).2.2.2) (fun _ => 1) b := by
    rw [merged_eq]
    simp only [combined,one_mul]
  rw [packedBin,he]
  rw [he] at hc
  rw [combined_read _ _ _ _ _ _ _ hc _ hd]
  simp only [bins,one_mul]

#print axioms merged_digit
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
