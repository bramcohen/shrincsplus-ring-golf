/-! SourceLean2752.md, Support for the installed Walk transpose. -/
namespace SourceLaneIndices2752
set_option autoImplicit false

theorem indices (q b s A i j t k : Nat) (hs : s+b ≤ q) (ha : A ≤ b)
    (hi : i ≤ min 25 (b-A)) (hj : j ≤ b-A-i)
    (ht : t ≤ min A (25-i)) (hk : k ≤ A-t) :
    let p := i+t
    let D := j+k
    let H := min q (s+p) + (q-s-b+A-t) - k
    H = q-b+i+A-k ∧ p+D ≤ b ∧ q-b+p ≤ H ∧ H+D ≤ q := by
  dsimp only
  omega

#print axioms indices
end SourceLaneIndices2752
