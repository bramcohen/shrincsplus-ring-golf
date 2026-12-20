import Uniform2754HighSourceOrderedEventOrdPackPower

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {α : Type} [Fintype α] (m n : ℕ)
  (x y u v weight : α → ℕ)

def combined (B : ℕ) :=
  ∑ t, weight t * ((x t + y t * B)^m * (u t + v t * B)^n)

def bins (d : ℕ) :=
  ∑ t, weight t * paired m n (x t) (y t) (u t) (v t) d

theorem combined_eq (B : ℕ) :
    combined m n x y u v weight B =
      vector B (m+n+1) (bins m n x y u v weight) := by
  simp only [combined,power_pair,vector,bins,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem combined_read {B : ℕ} (h : combined m n x y u v weight 1 < B)
    (d : ℕ) (hd : d ≤ m+n) :
    combined m n x y u v weight B / B^d % B = bins m n x y u v weight d := by
  rw [combined_eq] at h ⊢
  exact digit _ (by omega) h

theorem combined_cap {D B : ℕ} (h : (∑ i, weight i)*D^(m+n) < B)
    (hx : ∀ i, x i + y i ≤ D) (hu : ∀ i, u i + v i ≤ D) :
    combined m n x y u v weight 1 < B := by
  rw [sum_mul] at h
  apply lt_of_le_of_lt _ h
  apply sum_le_sum
  intro i _
  rw [mul_one,mul_one,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (hx i) m)
    (Nat.pow_le_pow_left (hu i) n))

#print axioms combined_read
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
