import SignLogCapMomentTraceData2752
import Alias29Rv
import Alias29Sim
import EvaluatedOrdinaryFailure

/-! # Run observations (CERT.3.2.7: `hdet`, `hmono` of `hit_chain`)

See docs/reduction/SignLogCapMomentObs2752.md.

* `calls_map`, `calls_query_bind`: calls of a map and of a query.
* `calls_execute_prefix`, `calls_execute_mono`: the calls of `n` steps are a prefix of the calls
  of `n+1` (of `T ≥ n`) steps.
* `obsAt`: the table revealed at the calls of the first `T` steps, at a fixed message.
* `obsAt_agree`, `runAt_det` (`hdet`), `obsAt_mono` (`hmono`).
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp Alias29.Contest RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option autoImplicit false
open Classical

theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    Uniform2752.Asked.calls h (f <$> p) = Uniform2752.Asked.calls h p := by
  rw [map_eq_bind_pure_comp, Uniform2752.Asked.calls_bind]
  simp

theorem calls_query_bind {β : Type} (h : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec β) :
    Uniform2752.Asked.calls h (HashSpec.query q >>= k) = q :: Uniform2752.Asked.calls h (k (h q)) := rfl

theorem calls_execute_prefix (h : Hash) (im : Image) :
    ∀ n (st : MachineState), Uniform2752.Asked.calls h (Riscv.execute im n st) <+: Uniform2752.Asked.calls h (Riscv.execute im (n + 1) st) := by
  intro n
  induction n with
  | zero =>
    intro st
    change [] <+: _
    exact List.nil_prefix
  | succ n ih =>
    intro st
    rcases hf : fetch im st with _ | i
    · have e : ∀ k, Uniform2752.Asked.calls h (Riscv.execute im (k + 1) st) = [] := fun k => by
        simp [Riscv.execute, hf]
      rw [e n, e (n + 1)]
    · rcases Classical.em (i = .base .ECALL) with hE | hE
      · subst hE
        by_cases h0 : st.getReg .x5 = 0 ∧ hashArgumentsValid st = true
        · rw [execute_hash n hf h0.1 h0.2, execute_hash (n + 1) hf h0.1 h0.2, calls_query_bind,
            calls_query_bind, calls_map, calls_map]
          exact (List.prefix_cons_inj _).mpr (ih _)
        · by_cases h1 : st.getReg .x5 = 1#64
          · have e : ∀ k, Uniform2752.Asked.calls h (Riscv.execute im (k + 1) st) = [] := fun k => by
              rw [execute_halt k hf h1]
              rfl
            rw [e n, e (n + 1)]
          · by_cases h0' : st.getReg .x5 = 0
            · have hv : hashArgumentsValid st = false := by
                cases hvv : hashArgumentsValid st
                · rfl
                · exact absurd ⟨h0', hvv⟩ h0
              have h0'' : st.getReg .x5 = 0#64 := h0'
              have h1' : st.getReg .x5 ≠ 1#64 := by rw [h0'']; decide
              have e : ∀ k, Uniform2752.Asked.calls h (Riscv.execute im (k + 1) st) = [] := fun k => by
                simp [Riscv.execute, hf, h0'', hv, h1']
              rw [e n, e (n + 1)]
            · have h0'' : st.getReg .x5 ≠ 0#64 := h0'
              have e : ∀ k, Uniform2752.Asked.calls h (Riscv.execute im (k + 1) st) = [] := fun k => by
                simp [Riscv.execute, hf, h0'', h1]
              rw [e n, e (n + 1)]
      · rcases hs : ordinaryStep st i with _ | t
        · have e : ∀ k, Uniform2752.Asked.calls h (Riscv.execute im (k + 1) st) = [] := fun k => by
            cases i with
            | base j =>
              cases j <;> first | exact absurd rfl hE | simp_all [Riscv.execute]
            | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
            | sraiw rd rs sh => simp [Riscv.execute, hf, hs]
          rw [e n, e (n + 1)]
        · rw [execute_ordinary n hf hs, execute_ordinary (n + 1) hf hs, calls_map, calls_map]
          exact ih t

theorem calls_execute_mono (h : Hash) (im : Image) (st : MachineState) {n T : ℕ} (hn : n ≤ T) :
    Uniform2752.Asked.calls h (Riscv.execute im n st) <+: Uniform2752.Asked.calls h (Riscv.execute im T st) := by
  induction hn with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (calls_execute_prefix h im _ st)

variable {D : Finset Query} (s : Submission) (sk : SecretKey) (m : Message)

/-- The table revealed at the calls of the first `T` steps of the sign run at message `m`. -/
def obsAt (T : ℕ) (g : D → BitVec 256) : D → Option (BitVec 256) :=
  fun q => if (q : Query) ∈ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
      (Riscv.execute (s.image .sign) T (entryOf s sk ((m, g) : Sample D)))
    then some (g q) else none

/-- Equal reveals: the hashes agree on the calls. -/
theorem obsAt_agree {T : ℕ} {g g' : D → BitVec 256} (e : obsAt s sk m T g = obsAt s sk m T g') :
    ∀ q ∈ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
        (Riscv.execute (s.image .sign) T (entryOf s sk ((m, g) : Sample D))),
      hashOf ((m, g') : Sample D) q = hashOf ((m, g) : Sample D) q := by
  intro q hq
  by_cases hD : q ∈ D
  · have ex := congrFun e ⟨q, hD⟩
    unfold obsAt at ex
    rw [if_pos hq] at ex
    have hval : g' ⟨q, hD⟩ = g ⟨q, hD⟩ := by
      split at ex
      · exact (Option.some.inj ex).symm
      · cases ex
    calc hashOf ((m, g') : Sample D) q = g' ⟨q, hD⟩ := hashOf_mem (x := ((m, g') : Sample D)) ⟨q, hD⟩
      _ = g ⟨q, hD⟩ := hval
      _ = hashOf ((m, g) : Sample D) q := (hashOf_mem (x := ((m, g) : Sample D)) ⟨q, hD⟩).symm
  · rw [hashOf_out hD, hashOf_out hD]

/-- **`hdet`.** Equal reveals at `T` fix the run up to `T`. -/
theorem runAt_det {T : ℕ} {g g' : D → BitVec 256} (e : obsAt s sk m T g = obsAt s sk m T g')
    {n : ℕ} (hn : n ≤ T) : runAt s sk ((m, g) : Sample D) n = runAt s sk ((m, g') : Sample D) n := by
  have ag := obsAt_agree s sk m e
  have pre := calls_execute_mono (hashOf ((m, g) : Sample D)) (s.image .sign)
    (entryOf s sk ((m, g) : Sample D)) hn
  have r := Uniform2752.Asked.eval_on_calls (hashOf ((m, g) : Sample D))
    (hashOf ((m, g') : Sample D)) _ fun q hq => ag q (pre.subset hq)
  unfold runAt
  exact r.symm

/-- **`hmono`.** Equal reveals at `T'` give equal reveals at `T ≤ T'`. -/
theorem obsAt_mono {T T' : ℕ} {g g' : D → BitVec 256} (hT : T ≤ T')
    (e : obsAt s sk m T' g = obsAt s sk m T' g') : obsAt s sk m T g = obsAt s sk m T g' := by
  have ag := obsAt_agree s sk m e
  have pre := calls_execute_mono (hashOf ((m, g) : Sample D)) (s.image .sign)
    (entryOf s sk ((m, g) : Sample D)) hT
  have agT : ∀ q ∈ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
      (Riscv.execute (s.image .sign) T (entryOf s sk ((m, g) : Sample D))),
      hashOf ((m, g') : Sample D) q = hashOf ((m, g) : Sample D) q :=
    fun q hq => ag q (pre.subset hq)
  have ec := calls_on_calls (hashOf ((m, g) : Sample D)) (hashOf ((m, g') : Sample D)) _ agT
  funext q
  unfold obsAt
  have ent : entryOf s sk ((m, g') : Sample D) = entryOf s sk ((m, g) : Sample D) := rfl
  rw [ent, ec]
  by_cases hq : (q : Query) ∈ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
      (Riscv.execute (s.image .sign) T (entryOf s sk ((m, g) : Sample D)))
  · rw [if_pos hq, if_pos hq]
    have h1 := agT q hq
    rw [hashOf_mem (x := ((m, g') : Sample D)) q, hashOf_mem (x := ((m, g) : Sample D)) q] at h1
    exact congrArg some h1.symm
  · rw [if_neg hq, if_neg hq]

#print axioms calls_execute_prefix
#print axioms calls_execute_mono
#print axioms obsAt_agree
#print axioms runAt_det
#print axioms obsAt_mono

end
end Alias29.U2752.LogCap.Price
