import Uniform2754HighSourceOrderedEventOrdPackTriple

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (m n : ℕ) (f g v : ℕ → ℕ)

def reverseTail (k : ℕ) := v (min n (m+n-k))

def extract (B : ℕ) :=
  product m n f g (reverseTail m n v) B / B^(m+n) % B

theorem read_product {B : ℕ}
    (cap : product m n f g (reverseTail m n v) 1 < B) :
    extract m n f g v B =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), f i * g j * v (min n (i+j)) := by
  rw [expand] at cap
  rw [extract,expand,digit _ (by omega) cap,coeff]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have h : i+j ≤ m+n := by have := mem_range.mp hi; have := mem_range.mp hj; omega
  rw [sum_eq_single (m+n-(i+j))]
  · rw [if_pos (by omega),reverseTail,Nat.sub_sub_self h]
  · intro k _ hk
    rw [if_neg (by omega)]
  simp only [mem_range]
  omega

#print axioms read_product
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
