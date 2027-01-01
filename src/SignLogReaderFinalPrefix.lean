import SignLogReaderTrace2752

/-! Statement and proofs; built by the lead before landing.

A newest observation survives later writes to other fields. -/
namespace Alias29.U2752.SignerLog.Reader
set_option autoImplicit false

theorem final_prefix {xs ys : List (Nat × Nat)} {i v : Nat} (fin : Final xs i v)
    (fresh : ∀ a ∈ ys, a.1 ≠ i) : Final (ys ++ xs) i v := by
  obtain ⟨before, after, eq, fr⟩ := fin
  refine ⟨ys ++ before, after, by rw [eq]; simp, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact fresh a h
  · exact fr a h

#print axioms final_prefix
end Alias29.U2752.SignerLog.Reader
