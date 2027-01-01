import SignLogReaderTrace2752

/-! Statement and proofs; built by the lead before landing.

The path fields 144 to 179 are final when each splits the log at its own
observation and only earlier-written fields come after it. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem path_final {xs : List (Nat × Nat)} {v : Nat → Nat}
    (split : ∀ j < 36, ∃ before after, xs = before ++ (179-j, v j) :: after ∧
      ∀ a ∈ before, a.1 < 144 ∨ ∃ q, j < q ∧ q < 36 ∧ a.1 = 179 - q)
    {i : Nat} (lo : 144 ≤ i) (hi : i < 180) : Final xs i (v (179-i)) := by
  obtain ⟨before, after, eq, fresh⟩ := split (179-i) (by omega)
  refine ⟨before, after, ?_, ?_⟩
  · rw [show 179 - (179 - i) = i by omega] at eq
    exact eq
  · intro a ha
    rcases fresh a ha with h | ⟨q, hq, hq36, hq2⟩
    · omega
    · omega

#print axioms path_final
end Alias29.U2752.SignerLog.Reader
