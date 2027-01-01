import SignLogReaderTrace2752

/-! Statement and proofs; built by the lead before landing.

A logged index that is observed at all has a newest observation. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem final_of_mem {i : Nat} : ∀ xs : List (Nat × Nat), (∃ v, (i,v) ∈ xs) →
    ∃ v, Final xs i v
  | [], ⟨_, h⟩ => absurd h List.not_mem_nil
  | (a,w) :: tl, ⟨v, h⟩ => by
    by_cases ha : a = i
    · exact ⟨w, [], tl, by simp [ha], by simp⟩
    · have hv : (i,v) ∈ tl := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd (congrArg Prod.fst e).symm ha
        · exact e
      obtain ⟨u, before, after, eq, fresh⟩ := final_of_mem tl ⟨v, hv⟩
      refine ⟨u, (a,w) :: before, after, by simp [eq], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact ha
      · exact fresh x e

#print axioms final_of_mem
end Alias29.U2752.SignerLog.Reader
