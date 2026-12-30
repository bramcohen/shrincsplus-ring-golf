import SignLogTraceReplay2752

/-!
Complete runs under two hashes (`SignLogHeapBounded2752.md` §6, "apply replay_glue to these
complete paths ... use end_unique on the two replays").

* `complete_unique`: two prefixes from one state `s`, under hashes `h₁` and `h₂`, that end at
  endpoints of one cut and whose request lists agree wherever both make the same request, have
  the same end state, length and list.
* `complete_same_hash`: the one-hash case.

No hypotheses beyond the run facts and the agreement on common requests.
-/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

variable {h₁ h₂ : Hash} {cut : MachineState → Prop} {s t₁ t₂ : MachineState} {n₁ n₂ : ℕ}
  {qs₁ qs₂ : List Query}

theorem complete_unique (p₁ : Prefix image h₁ cut s t₁ n₁) (tr₁ : TracePrefix h₁ cut s t₁ n₁ qs₁)
    (d₁ : Endpoint image cut t₁)
    (p₂ : Prefix image h₂ cut s t₂ n₂) (tr₂ : TracePrefix h₂ cut s t₂ n₂ qs₂)
    (d₂ : Endpoint image cut t₂)
    (common : ∀ q ∈ qs₁, q ∈ qs₂ → h₁ q = h₂ q) :
    t₁ = t₂ ∧ n₁ = n₂ ∧ qs₁ = qs₂ := by
  obtain ⟨⟨g₁,u₁⟩,⟨g₂,u₂⟩⟩ := replay_glue p₁ tr₁ p₂ tr₂ common
  exact end_unique g₁ d₁ g₂ d₂ u₁ u₂

theorem complete_same_hash (p₁ : Prefix image h₁ cut s t₁ n₁) (tr₁ : TracePrefix h₁ cut s t₁ n₁ qs₁)
    (d₁ : Endpoint image cut t₁)
    (p₂ : Prefix image h₁ cut s t₂ n₂) (tr₂ : TracePrefix h₁ cut s t₂ n₂ qs₂)
    (d₂ : Endpoint image cut t₂) :
    t₁ = t₂ ∧ n₁ = n₂ ∧ qs₁ = qs₂ :=
  end_unique p₁ d₁ p₂ d₂ tr₁ tr₂

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
