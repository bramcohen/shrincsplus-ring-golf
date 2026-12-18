import Alt131
namespace Alt131
def radix := A * 2^120
def rebuild (s y u : ℕ) := (u*5 + (s%5+5-y/524288%5)%5)*524288 + y%524288
def checkedJoin (s y u : ℕ) : Option ℕ :=
  let x := rebuild s y u
  if x < radix then some x else none

theorem accepts (x y h : ℕ) (low : x%524288 = y%524288) (hx : x < radix) :
    let s := residue x y + 5*(h%(2^128/5))
    let u := x / 524288 / 5
    s < 2^128 ∧ u / T_MSG < 509*2^80 ∧
      checkedJoin s y (u / T_MSG * T_MSG + u % T_MSG) = some x := by
  obtain ⟨hs,he⟩ := top_roundtrip x y h T_MSG low (by decide)
  dsimp only
  refine ⟨hs,?_,?_⟩
  · unfold radix A at hx
    unfold T_MSG
    omega
  · unfold checkedJoin rebuild
    dsimp only
    rw [he, if_pos hx]

theorem accepted {s y u x : ℕ} (hx : checkedJoin s y u = some x) :
    x < radix ∧ x%524288 = y%524288 ∧ x/524288/5 = u ∧ residue x y = s%5 := by
  unfold checkedJoin at hx
  dsimp only at hx
  split at hx
  · cases hx
    refine ⟨by assumption,?_⟩
    unfold residue rebuild
    omega
  · contradiction

-- The old range check alone would allow this incomplete bucket.
theorem partialBucket :
    let u := radix / (5*524288)
    u * (5*524288) < radix ∧ checkedJoin 0 0 u = some (u * (5*524288)) ∧
      checkedJoin 4 0 u = none := by decide +kernel
#print axioms accepts
#print axioms accepted
end Alt131
