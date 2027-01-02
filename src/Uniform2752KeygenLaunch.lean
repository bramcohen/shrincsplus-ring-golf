import Uniform2752KeygenFront
import HT3Launch2752

/-!
The launch part of `KeygenPath.Front`, per branch, from `HT3.Launch.keygen`.

**Realisability (generic).** `queryTrace h p` lists the queries along the `h`-path of `p`.
`realise`: if `(queryTrace h p).Nodup` for every `h`, every possible result of `p` (`Out p a`) is
`evalWithAnswerFn h p` for some `h`.

**Self-run with a stop and a cost (generic).** `selfRunUntil image stop k s` follows the machine
like `selfRun`, but returns at the first state meeting `stop`. It returns the state together with
the cost spent.
* `selfRunUntil_sim`: `SimRun image s (selfRunUntil image stop k s) k (fun t a c => a = (t, c))`.
* `until_of_runs`: a `LeafMark.Runs m h s w i j b` with `stop w` and `i ≤ k` makes the run under
  `h` stop at a `stop` state, within `i` steps, `j` cycles and `b` blocks.

**The launch.** `launchAt sk hd` gives `LaunchAt 29276477 380724 87096653 (Handoff sk) sk …`.
Here `Handoff sk t := ∃ h, HT3.Launch.Loaded .keygen h (sk.extractLsb' 128 128) 0x1020 … t` (at
pc `seek .keygen = 0x137c`). The one input is `hd : LaunchDistinct sk`: for every `h`, the queries
of the launch run are pairwise distinct.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-! ### Realisability -/

/-- The queries along the `h`-path. -/
def queryTrace (h : Hash) {α : Type} : OracleComp HashSpec α → List Query
  | oa => OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) oa

private theorem realise_aux {α : Type} (p : OracleComp HashSpec α) :
    ∀ (S : Set Query) (g : Hash),
      (∀ h : Hash, (∀ q ∈ S, h q = g q) → (queryTrace h p).Nodup ∧ ∀ q ∈ queryTrace h p, q ∉ S) →
      ∀ a, Out p a → ∃ h : Hash, (∀ q ∈ S, h q = g q) ∧ evalWithAnswerFn h p = a := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro S g _ a ha
    exact ⟨g, fun _ _ => rfl, (ha (fun b => b = x) rfl).symm⟩
  | query_bind q k ih =>
    intro S g hd a ha
    obtain ⟨v, hv⟩ : ∃ v, Out (k v) a :=
      ha (fun b => ∃ v, Out (k v) b) (fun v => (Out.all (k v)).mono fun b hb => ⟨v, hb⟩)
    have qS : q ∉ S := by
      have := (hd g (fun _ _ => rfl)).2 q
      exact this (List.mem_cons_self ..)
    let g' : Hash := Function.update g q v
    obtain ⟨h', agree, ev⟩ := ih v (insert q S) g' (by
      intro h hh
      have hq : h q = v := by rw [hh q (Set.mem_insert _ _)]; simp [g']
      have hS : ∀ r ∈ S, h r = g r := by
        intro r hr
        rw [hh r (Set.mem_insert_of_mem _ hr)]
        have : r ≠ q := fun e => qS (e ▸ hr)
        simp [g', this]
      obtain ⟨nd, out⟩ := hd h hS
      change (q :: queryTrace h (k (h q))).Nodup at nd
      change ∀ r ∈ q :: queryTrace h (k (h q)), r ∉ S at out
      rw [hq] at nd out
      refine ⟨(List.nodup_cons.mp nd).2, fun r hr hin => ?_⟩
      rcases hin with e | hin
      · exact (List.nodup_cons.mp nd).1 (e ▸ hr)
      · exact out r (List.mem_cons_of_mem _ hr) hin) a hv
    have hq : h' q = v := by rw [agree q (Set.mem_insert _ _)]; simp [g']
    refine ⟨h', fun r hr => ?_, ?_⟩
    · rw [agree r (Set.mem_insert_of_mem _ hr)]
      have : r ≠ q := fun e => qS (e ▸ hr)
      simp [g', this]
    · change evalWithAnswerFn h' (k (h' q)) = a
      rw [hq, ev]

/-- **Realisability.** Distinct queries on every path make every possible result realised. -/
theorem realise {α : Type} {p : OracleComp HashSpec α} (hd : ∀ h : Hash, (queryTrace h p).Nodup)
    {a : α} (ha : Out p a) : ∃ h : Hash, evalWithAnswerFn h p = a := by
  obtain ⟨h, _, e⟩ := realise_aux p ∅ (fun _ => 0) (fun h _ => ⟨hd h, fun _ _ hq => hq⟩) a ha
  exact ⟨h, e⟩

/-! ### Self-run with a stop and a cost -/

def hashCost (s : MachineState) : ExecCost :=
  ⟨1, ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks, (hashInput s).blocks, 1⟩

def stepCost (i : Instruction) : ExecCost := ⟨1, instructionCycles i, 0, 0⟩

open Classical in
/-- Follow the machine for at most `k` steps, returning at the first state meeting `stop`.
Return the state and the cost spent. -/
noncomputable def selfRunUntil (image : Image) (stop : MachineState → Prop) :
    Nat → MachineState → OracleComp HashSpec (MachineState × ExecCost)
  | 0, s => pure (s, ExecCost.zero)
  | k + 1, s =>
    if stop s then pure (s, ExecCost.zero) else
    match fetch image s with
    | none => pure (s, ExecCost.zero)
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0 && hashArgumentsValid s then
        hQuery (hashInput s) >>= fun a =>
          (fun r => (r.1, (hashCost s).add r.2)) <$> selfRunUntil image stop k (writeHash s a)
      else pure (s, ExecCost.zero)
    | some i =>
      match ordinaryStep s i with
      | none => pure (s, ExecCost.zero)
      | some t => (fun r => (r.1, (stepCost i).add r.2)) <$> selfRunUntil image stop k t

private theorem stayC (image : Image) (s : MachineState) (k : Nat) :
    SimRun image s (pure (s, ExecCost.zero)) k
      (fun t (a : MachineState × ExecCost) c => a = (t, c)) :=
  (SimRun.of_steps_val (s, ExecCost.zero) (Steps.refl s)).conseq (Nat.zero_le _)
    (fun _ _ _ h _ => by rw [h.2.1, h.1, h.2.2]; rfl)

theorem selfRunUntil_sim (image : Image) (stop : MachineState → Prop) :
    ∀ (k : Nat) (s : MachineState),
      SimRun image s (selfRunUntil image stop k s) k (fun t a c => a = (t, c))
  | 0, s => stayC image s 0
  | k + 1, s => by
    simp only [selfRunUntil]
    split
    · exact stayC image s _
    split
    · exact stayC image s _
    · rename_i hf
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine (SimRun.bind (m₂ := k)
          (P₂ := fun _ _ _ u b c₂ => ∃ a' : MachineState × ExecCost, a' = (u, c₂) ∧
            b = (a'.1, (hashCost s).add a'.2))
          (SimRun.of_hash hf hc.1 hc.2 rfl) ?_).conseq (by omega) ?_
        · rintro t a c ⟨rfl, _⟩ _
          exact SimRun.map (fun r : MachineState × ExecCost => (r.1, (hashCost s).add r.2))
            (selfRunUntil_sim image stop k _)
        · rintro u b c ⟨t, a, c₁, c₂, ⟨_, rfl⟩, _, ⟨a', e, rfl⟩, _, rfl⟩ _
          subst e
          rfl
      · exact stayC image s _
    · rename_i i _ hf
      split
      · exact stayC image s _
      · rename_i t hs
        refine (SimRun.steps_then (Steps.step hf hs (Steps.refl t))
          (SimRun.map (fun r : MachineState × ExecCost => (r.1, (stepCost i).add r.2))
            (selfRunUntil_sim image stop k t))).conseq (by omega) ?_
        rintro u a c ⟨c', ⟨a', e, rfl⟩, _, rfl⟩ _
        subst e
        rfl

theorem selfRunUntil_stopped {image : Image} {stop : MachineState → Prop} {h : Hash}
    {s : MachineState} (hs : stop s) (k : Nat) :
    evalWithAnswerFn h (selfRunUntil image stop k s) = (s, ExecCost.zero) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [selfRunUntil, if_pos hs]
    rfl

private theorem uncharge {e f : Execution} {a b c d : Nat}
    (h : e.charge a b = f.charge c d) (ha : a ≤ c) (hb : b ≤ d) :
    e = f.charge (c - a) (d - b) := by
  cases e
  cases f
  simp only [Execution.charge, Execution.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, by omega, by omega⟩

/-- The result of a stopped run: a `stop` state within the given steps, cycles and blocks. -/
def Good (stop : MachineState → Prop) (i j b : Nat) (E : MachineState × ExecCost) : Prop :=
  stop E.1 ∧ E.2.steps ≤ i ∧ E.2.cycles ≤ j ∧ E.2.blocks ≤ b

/-- A `Runs` segment to a `stop` state bounds the stopped run under the same answers. -/
theorem until_of_runs {m : LeafMark.Mode} {h : Hash} {stop : MachineState → Prop} :
    ∀ (i : Nat) {s w : MachineState} {j b : Nat} (k : Nat), LeafMark.Runs m h s w i j b →
      stop w → i ≤ k → Good stop i j b (evalWithAnswerFn h (selfRunUntil m.image stop k s))
  | 0, s, w, j, b, k, r, hw, _ => by
    have e := r 0
    change Execution.mk .unfinished s 0 0 = Execution.charge (Execution.mk .unfinished w 0 0) j b at e
    simp only [Execution.charge, Execution.mk.injEq] at e
    obtain ⟨_, hsw, _, _⟩ := e
    subst hsw
    rw [selfRunUntil_stopped hw]
    exact ⟨hw, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | i + 1, s, w, j, b, k, r, hw, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hs : stop s
    · rw [selfRunUntil_stopped hs]
      exact ⟨hs, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have r' : ∀ fuel, evalWithAnswerFn h (Riscv.execute m.image (fuel + i + 1) s) =
        (evalWithAnswerFn h (Riscv.execute m.image fuel w)).charge j b := fun fuel => by
      rw [show fuel + i + 1 = fuel + (i + 1) by omega]
      exact r fuel
    simp only [Riscv.execute] at r'
    simp only [selfRunUntil, if_neg hs]
    split
    next hf =>
      simp only [hf] at r'
      have e := congrArg Execution.exit (r' 0)
      simp [Riscv.execute, Execution.charge] at e
    next hf =>
      simp only [hf] at r'
      split
      next hc =>
        simp only [hc, ite_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at r'
        have r'' : ∀ fuel, (evalWithAnswerFn h (Riscv.execute m.image (fuel + i)
            (writeHash s (h (hashInput s))))).charge
              (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks =
            (evalWithAnswerFn h (Riscv.execute m.image fuel w)).charge j b := r'
        have c0 := r'' 0
        have hcy : ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks ≤ j := by
          have := congrArg Execution.cycles c0
          simp only [Execution.charge] at this
          change _ = j + 0 at this
          omega
        have hbl : (hashInput s).blocks ≤ b := by
          have := congrArg Execution.compressions c0
          simp only [Execution.charge] at this
          change _ = b + 0 at this
          omega
        have rs : LeafMark.Runs m h (writeHash s (h (hashInput s))) w i
            (j - ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (b - (hashInput s).blocks) :=
          fun fuel => uncharge (r'' fuel) hcy hbl
        obtain ⟨st, a1, a2, a3⟩ := until_of_runs i k rs hw (by omega)
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map,
          ShrincsGolfCandidate.S2795.Scheme.evalWithAnswerFn_hQuery]
        refine ⟨st, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add, hashCost] <;> omega
      next hc =>
        simp only [hc, Bool.false_eq_true, ite_false] at r'
        have e := congrArg Execution.exit (r' 0)
        split at e
        · split at e <;> simp [Riscv.execute, Execution.charge] at e
        · simp [Riscv.execute, Execution.charge] at e
    next i' hne hf =>
      simp only [hf] at r'
      split
      next hst =>
        simp only [hst] at r'
        have e := congrArg Execution.exit (r' 0)
        simp [Riscv.execute, Execution.charge] at e
      next t hst =>
        simp only [hst, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at r'
        have r'' : ∀ fuel, (evalWithAnswerFn h (Riscv.execute m.image (fuel + i) t)).charge
              (instructionCycles i') 0 =
            (evalWithAnswerFn h (Riscv.execute m.image fuel w)).charge j b := r'
        have hcy : instructionCycles i' ≤ j := by
          have := congrArg Execution.cycles (r'' 0)
          simp only [Execution.charge] at this
          change _ = j + 0 at this
          omega
        have rs : LeafMark.Runs m h t w i (j - instructionCycles i') (b - 0) :=
          fun fuel => uncharge (r'' fuel) hcy (Nat.zero_le _)
        obtain ⟨st, a1, a2, a3⟩ := until_of_runs i k rs hw (by omega)
        simp only [evalWithAnswerFn_map]
        refine ⟨st, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add, stepCost] <;> omega

/-! ### The launch -/

/-- The handoff of `HT3.Launch.keygen`: `Loaded` for some answer function, at the first parent seek. -/
def Handoff (sk : SecretKey) (t : MachineState) : Prop :=
  ∃ h : Hash, HT3.Launch.Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
    (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t

/-- The launch as an ideal: the machine until the first handoff state. -/
noncomputable def launchRun (sk : SecretKey) : OracleComp HashSpec (MachineState × ExecCost) :=
  selfRunUntil (images2752.image .keygen) (Handoff sk) 29276477 (initialState images2752 .keygen sk)

/-- **The per-answer obligation (T2).** The queries of the launch run are pairwise distinct. -/
def LaunchDistinct (sk : SecretKey) : Prop := ∀ h : Hash, (queryTrace h (launchRun sk)).Nodup

/-- **The launch, per branch,** from `HT3.Launch.keygen` and distinct queries. -/
theorem launchAt (sk : SecretKey) (hd : LaunchDistinct sk) :
    LaunchAt 29276477 380724 87096653 (Handoff sk) sk (Prod.fst <$> launchRun sk) := by
  have good : ∀ a, Out (launchRun sk) a →
      Handoff sk a.1 ∧ a.2.blocks ≤ 380724 ∧ a.2.cycles ≤ 87096653 := by
    intro a ha
    obtain ⟨h, rfl⟩ := realise hd ha
    obtain ⟨w, i, j, run, hi, hj, loaded⟩ := HT3.Launch.keygen Signer.image Verifier.image sk h
    obtain ⟨st, _, cy, bl⟩ := until_of_runs (stop := Handoff sk) i 29276477 run ⟨h, loaded⟩ hi
    exact ⟨st, bl, cy.trans hj⟩
  have inv : SimRun (images2752.image .keygen) (initialState images2752 .keygen sk) (launchRun sk)
      29276477 (fun t a c => a = (t, c) ∧
        (Handoff sk a.1 ∧ a.2.blocks ≤ 380724 ∧ a.2.cycles ≤ 87096653)) :=
    SimRun.inv (selfRunUntil_sim (images2752.image .keygen) (Handoff sk) 29276477
      (initialState images2752 .keygen sk)) ((Out.all (launchRun sk)).mono good)
  refine (SimRun.map Prod.fst inv).conseq le_rfl ?_
  rintro t b c ⟨a, ⟨e, H, bl, cy⟩, rfl⟩ _
  subst e
  have cy' : c.cycles ≤ 87096653 := cy
  exact ⟨rfl, bl, by omega, H⟩

end Alias29.U2752.KeygenPath
