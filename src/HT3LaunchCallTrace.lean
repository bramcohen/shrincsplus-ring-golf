import EvaluatedHashStep
import LeafMarkPlain
import Uniform2752AskedReads

/-! Ordered calls of a fixed-HASH run. One compression and a known first
ECALL determine the whole list, even when the suffix length varies. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls calls_bind)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 800000

variable {m : Mode} {h : Hash} {s t u : MachineState} {j k c d : Nat}

/-- Prefix of the actual call list, for arbitrary remaining interpreter fuel. -/
structure CallTrace (m : Mode) (h : Hash) (s t : MachineState) (k : Nat) (xs : List Query) :
    Prop where
  path : ∀ fuel, calls h (Riscv.execute m.image (fuel+k) s) =
    xs ++ calls h (Riscv.execute m.image fuel t)

theorem CallTrace.trans {xs ys : List Query} (p : CallTrace m h s t j xs)
    (q : CallTrace m h t u k ys) : CallTrace m h s u (j+k) (xs++ys) := by
  constructor
  intro fuel
  rw [Nat.add_comm j k, ← Nat.add_assoc, p.path, q.path, List.append_assoc]

private theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    calls h (f <$> p) = calls h p := by
  rw [map_eq_bind_pure_comp, calls_bind, Function.comp_apply, Uniform2752.Asked.calls_pure, List.append_nil]

theorem CallTrace.steps (p : Steps m.image s k c t) : CallTrace m h s t k [] := by
  constructor
  intro fuel
  rw [p.execute, calls_map, List.nil_append]

/-- With no charged blocks an unfinished prefix consists of ordinary steps. -/
private theorem ordinary (im : Image) (h : Hash) : ∀ n s,
    let r := evalWithAnswerFn h (Riscv.execute im n s)
    r.exit = .unfinished → r.compressions = 0 → Steps im s n r.cycles r.state := by
  intro n
  induction n with
  | zero => intro s _ _ _; exact Steps.refl s
  | succ n ih =>
    intro s
    dsimp only
    unfold Riscv.execute
    split
    · intro e; contradiction
    · split
      · intro _ hz
        exfalso
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hz
        change ((evalWithAnswerFn h (Riscv.execute im n _)).charge _
          (hashInput s).blocks).compressions = 0 at hz
        simp only [Execution.charge, Query.blocks] at hz
        omega
      · split
        · intro e
          change (if _ then Exit.success else Exit.failure) = .unfinished at e
          split at e <;> contradiction
        · intro e; contradiction
    · split
      · intro e; contradiction
      · rename_i hf _ next hs
        rw [evalWithAnswerFn_bind]
        intro e hz
        change ((evalWithAnswerFn h (Riscv.execute im n next)).charge _ 0).compressions = 0 at hz
        exact Steps.step hf hs (ih next e (by simpa [Execution.charge] using hz))

theorem CallTrace.single {q : Query} (prep : Steps m.image s j d u)
    (op : fetch m.image u = some (.base .ECALL)) (mode : u.getReg .x5 = 0)
    (ok : hashArgumentsValid u = true) (input : hashInput u = q)
    (run : Runs m h s t k c 1) (enough : j < k) : CallTrace m h s t k [q] := by
  let n := k - (j+1)
  let v := writeHash u (h q)
  let y := evalWithAnswerFn h (Riscv.execute m.image n v)
  have ex := run 0
  rw [show 0+k = n+1+j by unfold n; omega, prep.execute, evalWithAnswerFn_map,
    evaluated_hash_step h n op mode ok, input] at ex
  have unfinished : y.exit = .unfinished := congrArg Execution.exit ex
  have dest : y.state = t := congrArg Execution.state ex
  have count := congrArg Execution.compressions ex
  change 0 + (q.blocks + y.compressions) = 1 + 0 at count
  have silent : y.compressions = 0 := by unfold Query.blocks at count; omega
  have tail : Steps m.image v n y.cycles y.state := ordinary m.image h n v unfinished silent
  rw [dest] at tail
  constructor
  intro fuel
  rw [show fuel+k = (fuel+n+1)+j by unfold n; omega, prep.execute, calls_map,
    execute_hash (fuel+n) op mode ok, input, calls_bind, calls_map]
  change q :: calls h (Riscv.execute m.image (fuel+n) v) = _
  rw [tail.execute, calls_map]
  rfl

#print axioms CallTrace.trans
#print axioms CallTrace.steps
#print axioms CallTrace.single
end Alias29.U2752.HT3.Launch.Group
