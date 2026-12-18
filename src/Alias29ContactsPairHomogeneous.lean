import Alias29ContactsPairDigits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
variable {S T : Type} [Fintype S] [Fintype T]

theorem unpackWeighted (R q : ℕ) (w e : S → ℕ) (h : ∀ i, e i < q)
    (v : pack 1 w e < R) (F : ℕ → ℚ) :
    (∑ i, (w i:ℚ)*F (e i)) = ∑ j ∈ range q, (unpack R (pack R w e) j:ℚ)*F j := by
  have t : ∀ i ∈ univ, e i ∈ range q := fun i _ => mem_range.mpr (h i)
  simp only [pack,one_pow,mul_one] at v
  rw [←sum_fiberwise_of_maps_to t]
  apply sum_congr rfl
  intro j hj
  rw [recover _ _ _ _ h v j (mem_range.mp hj),atDegree,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem packHomogeneous (q : ℕ) (w e : S → ℕ) (t d : T → ℕ) (a : ℕ)
    (h : ∀ i, e i < q) (g : ∀ i, d i < q)
    (eq : ∀ X : ℕ, (pack X w e:ℚ) = a * (pack X t d:ℚ)) (F : ℕ → ℚ) :
    (∑ i, (w i:ℚ)*F (e i)) = (a:ℚ)*(∑ j, (t j:ℚ)*F (d j)) := by
  let y := fun j => a*t j
  have u (X : ℕ) : pack X w e = pack X y d := by
    have r : pack X y d = a * pack X t d := by simp [pack,y,mul_sum,mul_assoc]
    rw [r];exact_mod_cast eq X
  let R := pack 1 w e+1
  have lt : pack 1 w e < R := Nat.lt_succ_self _
  have lt' := lt
  rw [u] at lt'
  rw [unpackWeighted R q w e h lt F,u,←unpackWeighted R q y d g lt' F]
  simp [y,mul_sum,mul_assoc]
#print axioms packHomogeneous
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
