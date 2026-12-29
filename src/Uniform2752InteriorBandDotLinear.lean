import Uniform2752InteriorBandDotEntry
import Uniform2752InteriorBandDotAdd

/-! The physical linear form is the integer dot product divided
by the selection scale. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open Finset Uniform2752InteriorBandTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def vector (a : List ℕ) (D : ℕ) : Prices := fun i => (a.getD i.val 0 : ℚ) / D

theorem drop_index (a : List ℕ) (i : ℕ) :
    (sel a).getD i 0 = a.getD (2+i) 0 := by
  simp [sel,List.getD,List.getElem?_drop]

theorem dot_linear (a : List ℕ) (D n : ℕ) (z : ℤ) :
    linear (vector a D) n z =
      (dot (sel a) (Uniform2752InteriorBandTransport.coeff n z) : ℚ) / D := by
  let g := fun i x => (sel a).getD (Uniform2752InteriorBandTransport.kind i x) 0
  have eq : dot (sel a) (Uniform2752InteriorBandTransport.coeff n z) =
      ∑ p : Key, g p.1.val p.2.val *
        Uniform2752InteriorBandTransport.entry n z p.1.val p.2.val := by
    rw [(dot_coeff (sel a) n z).2,Fintype.sum_prod_type]
    simp only [cut_keys g n z]
    exact (Fin.sum_univ_eq_sum_range (fun i => ∑ x ∈ range (2^i+1),
      g i x * Uniform2752InteriorBandTransport.entry n z i x) 8).symm
  rw [linear_sum,eq,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  simp only [integer_entry,vector,integer_kind,Nat.cast_mul,g,drop_index,div_mul_eq_mul_div]

#print axioms dot_linear
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
