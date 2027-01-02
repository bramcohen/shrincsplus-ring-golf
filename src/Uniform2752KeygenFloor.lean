import HT3Launch2752
import HonestCompressionBlocks
import RunPreservesCost
import Uniform2752FloorBridge
import Images2752
import Assembly2752

/-!
Statement and proofs; built by the lead before landing.

How far the keygen row `hkg` of `SecurityInputsNarrow.security_inputs`
(`∀ h sk, 380724 ≤ calls h (machinePrograms images2752 .keygen sk)`) gets from
`HT3.Launch.keygen` (`HT3Launch2752`), the unconditional prefix of 380,724 compressions.
docs/reduction/TopInputs2752.md has the discussion.

* `keygen_compressions` (no hypothesis): the evaluated keygen run of `images2752` reports at
  least 380,724 compressions, for every hash function and secret key.
* `hkg_of_extra`: `hkg` follows from `extraBlocks h (images2752.run .keygen sk) = 0`, meaning every
  keygen query is one block, by `run_compressions_eq_calls_add`.
* `PrefixCalls m h s t k n`: the call count of `execute m.image (fuel + k) s` is that of
  `execute m.image fuel t` plus `n`, for every fuel. It is `LeafMark.Runs` with `calls` in place
  of the evaluated execution. It has `PrefixCalls.ordinary` (a `Steps` prefix makes no calls),
  `PrefixCalls.call` (one HASH makes one call) and `PrefixCalls.trans`, the primitives `Runs` is
  built from (`LeafMarkPlain`).
* `hkg_of_tree`: `hkg` from the key evidence `k` of `top2752` and
  `∀ h sk, 380721 ≤ hashCalls h (k.plan.tree sk)` (the three root calls make up the rest).
* `hkg_of_key_extra`: `hkg` from `k` and `extraBlocks h (k.plan.tree sk) = 0`: every query of the
  ideal plan tree is one block. The count comes from `keygen_compressions`.
* `hkg_of_prefix`: `hkg` follows from a `PrefixCalls` counterpart of `HT3.Launch.keygen`, that is
  `∃ w i, i ≤ CYCLE_LIMIT ∧ PrefixCalls .keygen h s w i 380724` from the keygen initial state.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (hashCalls hashCalls_bind hashCalls_map ExecSim)
open LeafMark (Mode Runs)

/-- The keygen initial state of `images2752`. -/
abbrev start (sk : SecretKey) : MachineState := initialState images2752 .keygen sk

theorem start_eq (sk : SecretKey) :
    start sk = initialState (submission Keygen.Image2752.image Signer.image Verifier.image)
      .keygen sk := rfl

/-- **At least 380,724 compressions in every keygen run of `images2752`.** -/
theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    380724 ≤ (evalWithAnswerFn h (images2752.run .keygen sk)).compressions := by
  obtain ⟨w, i, j, run, hi, _⟩ := HT3.Launch.keygen Signer.image Verifier.image sk h
  refine le_of_le_of_eq ?_ (Submission.run_compressions images2752 h .keygen sk).symm
  have hc : CYCLE_LIMIT = (CYCLE_LIMIT - i) + i := by
    have : i ≤ CYCLE_LIMIT := hi.trans (by decide)
    omega
  have e := run (CYCLE_LIMIT - i)
  rw [← hc] at e
  change 380724 ≤ (evalWithAnswerFn h (Riscv.execute (Mode.image .keygen) CYCLE_LIMIT
    (initialState (submission Keygen.Image2752.image Signer.image Verifier.image) .keygen sk))).compressions
  rw [e]
  simp only [Execution.charge]
  omega

/-- `hkg` when every keygen query is a single block. -/
theorem hkg_of_extra
    (extra : ∀ h sk, Alias29.Contest.extraBlocks h (images2752.run .keygen sk) = 0) :
    ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk) := by
  intro h sk
  refine le_of_le_of_eq ?_ (Uniform2752.FloorBridge.machine_calls images2752 h sk).symm
  have c := keygen_compressions h sk
  have e := Submission.run_compressions_eq_calls_add images2752 h .keygen sk
  rw [extra h sk, Nat.add_zero] at e
  exact c.trans_eq e

/-- `Runs` with the call count of the unevaluated execution in place of the evaluated record. -/
def PrefixCalls (m : Mode) (h : Hash) (s t : MachineState) (k n : ℕ) : Prop :=
  ∀ fuel, Alias29.Contest.calls h (Riscv.execute m.image (fuel + k) s) =
    Alias29.Contest.calls h (Riscv.execute m.image fuel t) + n

theorem PrefixCalls.trans {m : Mode} {h : Hash} {s t u : MachineState} {a b i j : ℕ}
    (x : PrefixCalls m h s t a b) (y : PrefixCalls m h t u i j) :
    PrefixCalls m h s u (a + i) (b + j) := by
  intro fuel
  rw [Nat.add_comm a i, ← Nat.add_assoc, x, y]
  omega

theorem PrefixCalls.ordinary {m : Mode} {h : Hash} {s t : MachineState} {a c : ℕ}
    (trace : Steps m.image s a c t) : PrefixCalls m h s t a 0 := by
  intro fuel
  rw [trace.execute, Alias29.Contest.calls_map, Nat.add_zero]

theorem PrefixCalls.call {m : Mode} {h : Hash} {s : MachineState}
    (op : fetch m.image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) :
    PrefixCalls m h s (writeHash s (h (hashInput s))) 1 1 := by
  intro fuel
  rw [execute_hash fuel op mode valid, Alias29.Contest.calls_bind, Alias29.Contest.calls_query,
    Alias29.Contest.calls_map]
  have : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
  rw [this]
  omega

/-- `hkg` from a call-counting counterpart of `HT3.Launch.keygen`. -/
theorem hkg_of_prefix
    (pre : ∀ h sk, ∃ w i, i ≤ CYCLE_LIMIT ∧ PrefixCalls .keygen h (start sk) w i 380724) :
    ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk) := by
  intro h sk
  obtain ⟨w, i, hi, p⟩ := pre h sk
  refine le_of_le_of_eq ?_ ((Uniform2752.FloorBridge.machine_calls images2752 h sk).trans
    (Uniform2752.FloorBridge.run_calls images2752 .keygen sk h)).symm
  have hc : CYCLE_LIMIT = (CYCLE_LIMIT - i) + i := by omega
  have e := p (CYCLE_LIMIT - i)
  rw [← hc] at e
  change 380724 ≤ Alias29.Contest.calls h (Riscv.execute (Mode.image .keygen) CYCLE_LIMIT (start sk))
  rw [e]
  omega

/-- `hkg` from the key evidence: the keygen run makes the plan tree's calls plus the three root
calls, by the simulation in `Keygen.Local.sim`. -/
theorem hkg_of_tree {A : Type} (k : KeyEvidence images2752 A)
    (tree : ∀ (h : Hash) (sk : SecretKey), 380721 ≤ hashCalls h (k.plan.tree sk)) :
    ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk) := by
  intro h sk
  have sim := (k.path sk).sim k.fits
  have c := sim.hashCalls_eq h
  have e := sim.eval h
  unfold Keygen.Result at e
  have r := (e.2.2.2.2.2.2 h).2
  have eq : Alias29.Contest.calls h (Alias29.Contest.machinePrograms images2752 .keygen sk) =
      hashCalls h (k.plan.tagged sk) :=
    (Uniform2752.FloorBridge.machine_calls images2752 h sk).trans
      ((Uniform2752.FloorBridge.run_calls images2752 .keygen sk h).trans c)
  refine le_of_le_of_eq ?_ eq.symm
  unfold Keygen.Plan.tagged at r ⊢
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map] at r
  simp only [hashCalls_bind, hashCalls_map, r]
  have := tree h sk
  omega

/-- `hkg` from the key evidence and one-block queries in the plan tree (a property of the ideal
model only): `Keygen.Local.run` gives compressions = tree blocks + 3, and
`keygen_compressions` gives at least 380,724. -/
theorem hkg_of_key_extra {A : Type} (k : KeyEvidence images2752 A)
    (extra : ∀ (h : Hash) (sk : SecretKey), Alias29.Contest.extraBlocks h (k.plan.tree sk) = 0) :
    ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk) := by
  refine hkg_of_tree k (fun h sk => ?_)
  have r : (evalWithAnswerFn h (images2752.run .keygen sk)).compressions =
      ShrincsGolfCandidate.S2795.Scheme.compBlocks h (k.plan.tree sk) + 3 :=
    ((k.path sk).run k.fits h).2.1
  have c := keygen_compressions h sk
  have e := Alias29.Contest.compBlocks_eq_calls_add h (k.plan.tree sk)
  rw [extra h sk, Nat.add_zero] at e
  rw [← Uniform2752.FloorBridge.calls_eq_hashCalls]
  omega

end Alias29.U2752.KeygenFloor
