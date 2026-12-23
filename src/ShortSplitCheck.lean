import EvaluatedSplitBudget

/-! UNTESTED. The verification budget check at 550601 steps split at an arbitrary prefix length
`a ≤ 550601`. Both directions: the check (cycles at most 550600 and compressions at most 2258)
holds exactly when the `a`-step prefix satisfies it and, only when the prefix is unfinished, the
continuation of `550601 - a` steps from the actual prefix state fits the residual cycles and
compressions. Early exits (terminal prefixes) need no tail condition; costs are charged after an
unfinished prefix only. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem short_check_split_iff (image : Image) (hash : Hash) (s : MachineState) (a : Nat)
    (ha : a ≤ 550601) :
    ((evalWithAnswerFn hash (Riscv.execute image 550601 s)).cycles ≤ 550600 ∧
      (evalWithAnswerFn hash (Riscv.execute image 550601 s)).compressions ≤ 2258) ↔
    (((evalWithAnswerFn hash (Riscv.execute image a s)).cycles ≤ 550600 ∧
        (evalWithAnswerFn hash (Riscv.execute image a s)).compressions ≤ 2258) ∧
      ((evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished →
        (evalWithAnswerFn hash (Riscv.execute image (550601 - a)
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).cycles ≤
            550600 - (evalWithAnswerFn hash (Riscv.execute image a s)).cycles ∧
        (evalWithAnswerFn hash (Riscv.execute image (550601 - a)
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).compressions ≤
            2258 - (evalWithAnswerFn hash (Riscv.execute image a s)).compressions)) := by
  have e : a + (550601 - a) = 550601 := Nat.add_sub_cancel' ha
  have hc := split_cycles_le_iff image hash a s (550601 - a) 550600
  have hk := split_compressions_le_iff image hash a s (550601 - a) 2258
  rw [e] at hc hk
  rw [hc, hk]
  constructor
  · rintro ⟨⟨c1, c2⟩, ⟨k1, k2⟩⟩
    exact ⟨⟨c1, k1⟩, fun hu => ⟨c2 hu, k2 hu⟩⟩
  · rintro ⟨⟨c1, k1⟩, h2⟩
    exact ⟨⟨c1, fun hu => (h2 hu).1⟩, ⟨k1, fun hu => (h2 hu).2⟩⟩

#print axioms short_check_split_iff
end ShrincsGolfCandidate.M167_2832.Machine.Rv
