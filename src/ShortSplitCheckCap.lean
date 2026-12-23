import EvaluatedSplitBudget

/-! UNTESTED. `ShortSplitCheck` for an arbitrary declared cap `C` with the fuel `C + 1` and a
compression ceiling `K`: split at any prefix `a ≤ C + 1`. The check holds exactly when the prefix
satisfies it and, only when unfinished, the continuation of `C + 1 - a` steps from the actual prefix
state fits the residual cycles and compressions. Terminal prefixes (early exits) need no tail
condition. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem short_check_split_iff_cap (image : Image) (hash : Hash) (s : MachineState) (C K a : Nat)
    (ha : a ≤ C + 1) :
    ((evalWithAnswerFn hash (Riscv.execute image (C + 1) s)).cycles ≤ C ∧
      (evalWithAnswerFn hash (Riscv.execute image (C + 1) s)).compressions ≤ K) ↔
    (((evalWithAnswerFn hash (Riscv.execute image a s)).cycles ≤ C ∧
        (evalWithAnswerFn hash (Riscv.execute image a s)).compressions ≤ K) ∧
      ((evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished →
        (evalWithAnswerFn hash (Riscv.execute image (C + 1 - a)
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).cycles ≤
            C - (evalWithAnswerFn hash (Riscv.execute image a s)).cycles ∧
        (evalWithAnswerFn hash (Riscv.execute image (C + 1 - a)
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).compressions ≤
            K - (evalWithAnswerFn hash (Riscv.execute image a s)).compressions)) := by
  have e : a + (C + 1 - a) = C + 1 := Nat.add_sub_cancel' ha
  have hc := split_cycles_le_iff image hash a s (C + 1 - a) C
  have hk := split_compressions_le_iff image hash a s (C + 1 - a) K
  rw [e] at hc hk
  rw [hc, hk]
  constructor
  · rintro ⟨⟨c1, c2⟩, ⟨k1, k2⟩⟩
    exact ⟨⟨c1, k1⟩, fun hu => ⟨c2 hu, k2 hu⟩⟩
  · rintro ⟨⟨c1, k1⟩, h2⟩
    exact ⟨⟨c1, fun hu => (h2 hu).1⟩, ⟨k1, fun hu => (h2 hu).2⟩⟩

#print axioms short_check_split_iff_cap
end ShrincsGolfCandidate.M167_2832.Machine.Rv
