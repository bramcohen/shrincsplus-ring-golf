import Cohort
namespace Short2755.Primary.Trio.Track
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def rates (n : ℕ) (z : ℚ) := List.replicate n ((1,z):Rate)

theorem monomial (xs : List Rate) (n : ℕ) (r : ℚ) (p : 0 ≤ r)
    (h : ∀ k, 0 ≤ poly xs k) : ∀ k, 0 ≤ poly (rates n r ++ xs) k := by
  induction n with
  | zero => simpa only [rates,List.replicate_zero,List.nil_append] using h
  | succ n ih =>
    intro k
    rw [rates,List.replicate_succ,List.cons_append,poly]
    apply add_nonneg (mul_nonneg (by norm_num) (ih _))
    apply mul_nonneg p
    split
    · exact le_rfl
    · exact ih _

theorem liftRates (xs ys : List Rate) (n : ℕ) (r s : ℚ) (p : 0 ≤ r) (q : r ≤ s)
    (nn : ∀ k, 0 ≤ poly xs k) (h : ∀ k, poly xs k ≤ poly ys k) :
    ∀ k, poly (rates n r ++ xs) k ≤ poly (rates n s ++ ys) k := by
  induction n with
  | zero => simpa only [rates,List.replicate_zero,List.nil_append] using h
  | succ n ih =>
    intro k
    have a := monomial xs n r p nn
    rw [rates,rates,List.replicate_succ,List.replicate_succ,
      List.cons_append,List.cons_append,poly,poly]
    apply add_le_add (mul_le_mul_of_nonneg_left (ih k) (by norm_num))
    apply mul_le_mul q _ _ (p.trans q)
    · split
      · exact le_rfl
      · exact ih _
    · split
      · exact le_rfl
      · exact a _

theorem ageIncrease (t n m h y : ℕ) (seven : Bool) (r : ℕ) :
    poly (trigger t seven (n+m) h y) r ≤ poly (trigger t seven n (m+h) y) r := by
  let tail := rates h (1/2) ++ (rates y (recent t seven) ++ [])
  have a : 0 ≤ recent t seven := by unfold recent; split_ifs <;> norm_num
  have b : ∀ k, 0 ≤ poly tail k :=
    monomial _ h _ (by norm_num) (monomial [] y _ a (by intro k; rw [poly]; split <;> norm_num))
  have v := oldAge t
  have c := liftRates tail tail m _ _ v.1 v.2 b (fun _ => le_rfl)
  have d := liftRates _ _ n _ _ v.1 le_rfl (monomial _ m _ v.1 b) c r
  simpa only [tail,rates,trigger,recent,dormant,List.replicate_add,
    List.append_assoc,List.append_nil] using d

theorem conservative (t n n' z z' h y : ℕ) (seven : Bool) (r : ℕ)
    (more : z ≤ z') (total : n + z = n' + z') :
    poly (trigger t seven n (z+h) y) r ≤ poly (trigger t seven n' (z'+h) y) r := by
  have u := ageIncrease t n' (z'-z) (z+h) y seven r
  rwa [show n'+(z'-z)=n by omega,show z'-z+(z+h)=z'+h by omega] at u
#print axioms conservative
end
end Short2755.Primary.Trio.Track
