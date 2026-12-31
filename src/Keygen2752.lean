import Alias29Sim
import Alias29Cycles
import StepsVerificationPaths
import RunOutputExact
import RunPreservesCost

/-! Keygen from local RISC-V paths, without importing a specific image.
A top-tree miss takes the fallback path through the same root computation.
The three final one-block calls and the halting ECALL are charged separately.
The sizes and buffer offsets come from the submission. -/

namespace Alias29.U2752.Keygen
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme

variable {s : Submission} {t : MachineState} {p : OracleComp HashSpec PublicKey} {n aux : Nat}

def Written (s : Submission) (t : MachineState) (pk : PublicKey) : Prop :=
  fetch (s.image .keygen) t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  t.getReg .x10 = 0#64 ∧ readBuffer t s.layout.publicKey 16 = pk

/-- Hash-free segments between one-block calls. The next segment can depend
on the returned digest. The ordinary cycle allowance excludes the last ECALL. -/
inductive FinalPath (s : Submission) :
    MachineState → OracleComp HashSpec PublicKey → Nat → Nat → Prop
  | finish {u t : MachineState} {pk : PublicKey} {k b aux : Nat}
      (st : Steps (s.image .keygen) u k b t) (fits : b ≤ aux) (out : Written s t pk) :
      FinalPath s u (pure pk) 0 aux
  | hash {u t : MachineState} {q : Query} {f : BitVec 256 → OracleComp HashSpec PublicKey}
      {k b n aux : Nat}
      (st : Steps (s.image .keygen) u k b t) (fits : b ≤ aux)
      (op : fetch (s.image .keygen) t = some (.base .ECALL)) (mode : t.getReg .x5 = 0#64)
      (args : hashArgumentsValid t = true) (input : hashInput t = q) (one : q.blocks = 1)
      (next : ∀ a, FinalPath s (writeHash t a) (f a) n (aux - b)) :
      FinalPath s u (hQuery q >>= f) (n+1) aux

theorem FinalPath.cost (path : FinalPath s t p n aux) (h : Hash) :
    compBlocks h p = n ∧ hashCalls h p = n := by
  induction path with
  | finish => simp
  | @hash u t q f k b n aux st fits op mode args input one next ih =>
    rw [compBlocks_bind, hashCalls_bind, compBlocks_hQuery, hashCalls_hQuery, one,
      (ih _).1, (ih _).2, Nat.add_comm]
    exact ⟨rfl, rfl⟩

def Final (s : Submission) (n aux : Nat) (t : MachineState) (pk : PublicKey) (c : ExecCost) :=
  Written s t pk ∧ c.blocks = n ∧ c.calls = n ∧ c.cycles ≤ 130*n + aux

theorem FinalPath.sim (path : FinalPath s t p n aux) :
    SimRun (s.image .keygen) t p (aux+n) (Final s n aux) := by
  induction path with
  | finish st fits out =>
    refine (SimRun.of_steps_val _ st).conseq (by have := st.le_cycles; omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨out, rfl, rfl, by simpa using fits⟩
  | @hash u t q f k b n aux st fits op mode args input one next ih =>
    have h := SimRun.steps_then st (SimRun.of_hash op mode args input)
    refine (SimRun.bind (ideal₂ := f) (m₂ := aux-b+n)
      (P₂ := fun _ _ _ => Final s n (aux-b)) h ?_).conseq (by have := st.le_cycles; omega) ?_
    · rintro _ a _ ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
      exact ih a
    · rintro _ _ _ ⟨_, a, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨out, blocks, calls, cycles⟩, _, rfl⟩ _
      refine ⟨out, ?_, ?_, ?_⟩ <;>
        simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, one] <;> omega

/-- The ordinary cycles cover the entry, tree, finalization and halt.
The tree step allowance can include its full oracle charge. -/
structure Budget where
  entry : Nat
  treeBlocks : Nat
  treeAux : Nat
  rootAux : Nat

def Budget.treeLimit (b : Budget) := 130*b.treeBlocks + b.treeAux
def Budget.ordinary (b : Budget) := b.entry + b.treeAux + b.rootAux + 1
def Budget.bound (b : Budget) := 130*(b.treeBlocks + 3) + b.ordinary

/-- Reference allowances from Alias29PkExecution and Alias29PkTail.
A candidate must separately prove that its paths meet these allowances. -/
def reference : Budget := ⟨8, 491159, 104547528, 150⟩

theorem reference_bounds :
    reference.bound = 168398747 ∧ reference.bound ≤ Cycles.keygen ∧
    Cycles.keygen < CYCLE_LIMIT := by decide +kernel

structure Plan (A : Type) where
  tree : SecretKey → OracleComp HashSpec (Option A)
  fallback : A
  root : A → OracleComp HashSpec PublicKey

variable {A : Type} {b : Budget} {pkey : Plan A} {sk : SecretKey}

/-- Keep the chosen root input in the result so the exact tail charge
can be recovered on the path selected by a fixed oracle. -/
def Plan.tagged (d : Plan A) (sk : SecretKey) : OracleComp HashSpec (A × PublicKey) :=
  d.tree sk >>= fun x => Prod.mk (x.getD d.fallback) <$> d.root (x.getD d.fallback)

/-- An ordinary entry path followed by the top-tree simulation. At its
return point show a finalization path for the result, including `none`. -/
def Local (s : Submission) (b : Budget) (d : Plan A) (sk : SecretKey) : Prop :=
  ∃ t k w, Steps (s.image .keygen) (initialState s .keygen sk) k w t ∧ w ≤ b.entry ∧
    SimRun (s.image .keygen) t (d.tree sk) b.treeLimit (fun u x c =>
      c.blocks ≤ b.treeBlocks ∧ c.cycles ≤ 130*c.blocks + b.treeAux ∧
      FinalPath s u (d.root (x.getD d.fallback)) 3 b.rootAux)

def Result (s : Submission) (b : Budget) (d : Plan A) (e : Execution) (v : A × PublicKey)
    (blocks calls : Nat) : Prop :=
  e.exit = .success ∧ readBuffer e.state s.layout.publicKey 16 = v.2 ∧
  e.compressions = blocks ∧ blocks ≤ b.treeBlocks + 3 ∧ 3 ≤ calls ∧
  e.cycles ≤ 130*blocks + b.ordinary ∧
  ∀ h : Hash, compBlocks h (d.root v.1) = 3 ∧ hashCalls h (d.root v.1) = 3

theorem Local.sim (localRun : Local s b pkey sk) (fits : b.bound < CYCLE_LIMIT) :
    ExecSim (Result s b pkey)
      (Riscv.execute (s.image .keygen) CYCLE_LIMIT (initialState s .keygen sk))
      (pkey.tagged sk) := by
  obtain ⟨t, k, w, st, entry, tree⟩ := localRun
  have run := SimRun.steps_then st tree
  have fuel : k + b.treeLimit + (b.rootAux + 3) + 1 ≤ CYCLE_LIMIT := by
    have := st.le_cycles
    unfold Budget.bound Budget.ordinary at fits
    unfold Budget.treeLimit
    omega
  unfold Plan.tagged
  refine (SimRun.bind (m₂ := b.rootAux + 3)
    (P₂ := fun _ x _ u v c => ∃ pk, Final s 3 b.rootAux u pk c ∧
      v = (x.getD pkey.fallback, pk)) run ?_).halt fuel ?_
  · rintro _ _ _ ⟨_, ⟨_, _, path⟩, _, _⟩ _
    exact SimRun.map _ path.sim
  · rintro _ _ _ ⟨_, _, _, _, ⟨a, ⟨blocks, cyc, path⟩, _, rfl⟩, _,
      ⟨pk, ⟨⟨op, mode, ok, read⟩, nb, nc, fuel'⟩, rfl⟩, _, rfl⟩ _
    refine ⟨op, mode, ?_, read, rfl, ?_, ?_, ?_, path.cost⟩
    · simp [ok]
    all_goals simp only [ExecCost.add, Budget.ordinary]; omega

/-- Read back the key and the exact cost, including the three root calls.
No success hypothesis on the tree is needed. -/
theorem Local.run (localRun : Local s b pkey sk) (fits : b.bound < CYCLE_LIMIT) (h : Hash) :
    let x := (evalWithAnswerFn h (pkey.tree sk)).getD pkey.fallback
    let r := evalWithAnswerFn h (s.run .keygen sk)
    r.output = some (evalWithAnswerFn h (pkey.root x)) ∧
    r.compressions = compBlocks h (pkey.tree sk) + 3 ∧
    r.compressions ≤ b.treeBlocks + 3 ∧
    r.cycles ≤ 130*r.compressions + b.ordinary ∧ r.cycles ≤ b.bound := by
  have ok := (localRun.sim fits).eval h
  unfold Result Plan.tagged at ok
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, compBlocks_bind, compBlocks_map] at ok
  obtain ⟨exit, read, charge, blocks, _, cycles, tail⟩ := ok
  dsimp only
  rw [s.run_output_of_success h .keygen sk exit, s.run_cycles h .keygen sk,
    s.run_compressions h .keygen sk, charge]
  exact ⟨congrArg some read, congrArg (compBlocks h (pkey.tree sk) + ·) (tail h).1, blocks, cycles,
    cycles.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ blocks) _)⟩

/-- The two keygen premises of completeness and termination. -/
theorem total_and_terminates (paths : ∀ sk, Local s b pkey sk) (fits : b.bound < CYCLE_LIMIT) :
    (∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk) ∧
    (∀ (h : Hash) (sk : SecretKey),
      (evalWithAnswerFn h (s.run .keygen sk)).cycles < CYCLE_LIMIT) := by
  constructor
  · intro h sk
    exact ⟨_, ((paths sk).run fits h).1⟩
  · intro h sk
    exact lt_of_le_of_lt ((paths sk).run fits h).2.2.2.2 fits

/-- A signature-size change needs no new keygen proof if the actual keygen
image and the two key offsets are preserved. This equality includes failed
runs and their costs, even when the other programs change. -/
theorem same_keygen {a b : Submission} (image : a.image .keygen = b.image .keygen)
    (input : a.layout.secretKey = b.layout.secretKey)
    (output : a.layout.publicKey = b.layout.publicKey) (sk : SecretKey) :
    a.run .keygen sk = b.run .keygen sk := by
  simp only [Submission.run, initialState, inputBuffers, readOutput, image, input, output]
  rfl

#print axioms same_keygen
#print axioms FinalPath.cost
#print axioms FinalPath.sim
#print axioms reference_bounds
#print axioms Local.sim
#print axioms Local.run
#print axioms total_and_terminates
end Alias29.U2752.Keygen

-- rss41002
