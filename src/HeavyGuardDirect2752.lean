import HeavyGuardBudget2752

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {S : Finset Arc} {r : ℤ}

namespace Guard

def Destination (n : ℕ) (r : ℤ) : Prop :=
  9 ≤ n ∧ (n = 9 → ∃ t j : ℤ, 256 ≤ t ∧ t ≤ 511 ∧ 512 ≤ j ∧ j ≤ 1537 ∧ r = t+j)

theorem mixed {n : ℕ} (dest : Destination n r)
    (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit n r x) :
    ∑ x ∈ S, price n x ≤ directCap false n := by
  by_cases nine : n = 9
  · subst n
    obtain ⟨t,j,l,u,a,b,rfl⟩ := dest.2 rfl
    exact guard_nine h sub l u a b hit
  by_cases ten : n = 10
  · subst n
    exact guard_ten h sub hit
  have lo := dest.1
  simpa [directCap,nine,ten] using direct_sum h sub hit (by omega) (fun e => (ten e).elim)

theorem triples_bound {n : ℕ} (dest : Destination n r)
    (h : Minimal S) (sub : S ⊆ early) (hit : ∀ x ∈ S, Hit n r x) :
    ∑ x ∈ S, (raw n x : ℚ) ≤ directCap true n := by
  by_cases nine : n = 9
  · subst n
    obtain ⟨t,j,l,u,a,b,rfl⟩ := dest.2 rfl
    exact guard_nine_triple h sub l u a b hit
  by_cases ten : n = 10
  · subst n
    exact guard_ten_triple h sub hit
  have lo := dest.1
  simpa [directCap,nine,ten] using triple_sum h sub hit (by omega) (fun e => (ten e).elim)

end Guard

#print axioms Guard.mixed
#print axioms Guard.triples_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
