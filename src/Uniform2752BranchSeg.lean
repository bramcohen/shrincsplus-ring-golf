import Uniform2752KeygenLaunch

/-!
# Per-branch segments of a machine run

`LeafMark.Runs m h s t i j b` is a statement under one answer function `h`. `Seg image s i j b P`
is the per-branch counterpart: on every branch of the canonical `i`-step self-run from `s`
(`selfRunC`, which never stops on purpose), the run spends exactly `i` steps, `j` cycles and `b`
blocks and ends in a state meeting `P`. Every answer to every HASH call is covered, including
answers no single answer function gives, so the result feeds `SimRun` and `Keygen.Local`.

* `Seg.of_sim`: any exact-cost `SimRun`, whatever its ideal returns, gives a `Seg`
  (via `ExecSim.couple`, which lines up two simulations of the same execution).
* `Seg.zero`, `Seg.steps`, `Seg.call`, `Seg.trans`, `Seg.mono`, `Seg.cast`: the `Runs` toolkit.
* `Seg.sim`: back to a `SimRun` of the self-run, returning the reached state.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-! ### Inverting `ExecSim` -/

private def contAt {α : Type} (v : BitVec 256) (oa : OracleComp HashSpec α) :
    OracleComp HashSpec α :=
  OracleComp.construct (fun x => (pure x : OracleComp HashSpec α)) (fun _ c _ => c v) oa

private theorem query_ne_pure {α : Type} (q : Query) (f : BitVec 256 → OracleComp HashSpec α)
    (x : α) : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) ≠ pure x := by
  intro e
  have t := congrArg (queryTrace (fun _ => 0)) e
  change q :: queryTrace (fun _ => 0) (f 0) = [] at t
  exact List.cons_ne_nil _ _ t

private theorem query_inj {α : Type} {q q' : Query} {f f' : BitVec 256 → OracleComp HashSpec α}
    (e : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) =
      (HashSpec.query q' : OracleComp HashSpec (BitVec 256)) >>= f') : q = q' ∧ f = f' := by
  have hq : q = q' := by
    have t := congrArg (queryTrace (fun _ => 0)) e
    change q :: queryTrace (fun _ => 0) (f 0) = q' :: queryTrace (fun _ => 0) (f' 0) at t
    exact (List.cons.inj t).1
  subst hq
  refine ⟨rfl, funext fun v => ?_⟩
  have t := congrArg (contAt v) e
  exact t

private theorem pure_inj' {α : Type} {x y : α} (e : (pure x : OracleComp HashSpec α) = pure y) :
    x = y := by
  have t := congrArg (evalWithAnswerFn (fun _ => 0)) e
  simpa using t

/-- The two shapes of an `ExecSim`. -/
private theorem ExecSim.shape {α : Type} {R : Execution → α → Nat → Nat → Prop}
    {e : OracleComp HashSpec Execution} {i : OracleComp HashSpec α} (h : ExecSim R e i) :
    (∃ ex a, e = pure ex ∧ i = pure a ∧ R ex a 0 0) ∨
    (∃ q f g, e = (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f ∧
      i = (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g ∧
      ∀ v, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f v) (g v)) := by
  cases h with
  | pure h => exact .inl ⟨_, _, rfl, rfl, h⟩
  | query_bind h => exact .inr ⟨_, _, _, rfl, rfl, h⟩

/-- Two simulations of one execution agree leaf by leaf. -/
theorem ExecSim.couple {α : Type} {R₁ : Execution → α → Nat → Nat → Prop}
    {e : OracleComp HashSpec Execution} {i₁ : OracleComp HashSpec α} (h₁ : ExecSim R₁ e i₁) :
    ∀ {β : Type} {R₂ : Execution → β → Nat → Nat → Prop} {i₂ : OracleComp HashSpec β},
      ExecSim R₂ e i₂ →
        ExecSim (fun ex b bl ca => R₂ ex b bl ca ∧ ∃ a, R₁ ex a bl ca) e i₂ := by
  induction h₁ with
  | @pure R ex a hR =>
    intro β R₂ i₂ h₂
    rcases ExecSim.shape h₂ with ⟨ex', b, he, hi, h⟩ | ⟨q, f, g, he, _, _⟩
    · have := pure_inj' he
      subst this hi
      exact .pure ⟨h, a, hR⟩
    · exact absurd he.symm (query_ne_pure _ _ _)
  | @query_bind R q f g _ ih =>
    intro β R₂ i₂ h₂
    rcases ExecSim.shape h₂ with ⟨ex', b, he, _, _⟩ | ⟨q', f', g', he, hi, h⟩
    · exact absurd he (query_ne_pure _ _ _)
    · obtain ⟨rfl, rfl⟩ := query_inj he
      subst hi
      exact .query_bind fun v => ih v (h v)

/-- A property of every leaf relation is a path invariant of the ideal. -/
theorem ExecSim.pathInv {α : Type} {R : Execution → α → Nat → Nat → Prop}
    {e : OracleComp HashSpec Execution} {i : OracleComp HashSpec α} (h : ExecSim R e i) :
    ∀ {Q : α → Prop}, (∀ ex b bl ca, R ex b bl ca → Q b) → PathInv Q i := by
  induction h with
  | pure hR => intro Q hQ; exact hQ _ _ _ _ hR
  | query_bind _ ih => intro Q hQ; exact fun v => ih v fun ex b bl ca r => hQ ex b _ _ r

theorem ExecSim.map_both {α β : Type} {R : Execution → α → Nat → Nat → Prop}
    {R' : Execution → β → Nat → Nat → Prop} {e : OracleComp HashSpec Execution}
    {i : OracleComp HashSpec α} (f : Execution → Execution) (g : α → β) (h : ExecSim R e i)
    (hR : ∀ ex a bl ca, R ex a bl ca → R' (f ex) (g a) bl ca) :
    ExecSim R' (e >>= fun r => pure (f r)) (g <$> i) := by
  induction h generalizing R' with
  | pure h => simpa using ExecSim.pure (hR _ _ _ _ h)
  | query_bind _ ih =>
    rw [bind_assoc, map_bind]
    exact .query_bind fun v => ih v fun ex a bl ca r => hR ex a _ _ r

/-! ### The canonical self-run -/

/-- The self-run that never stops on purpose. -/
noncomputable abbrev selfRunC (image : Image) (k : Nat) (s : MachineState) :
    OracleComp HashSpec (MachineState × ExecCost) :=
  selfRunUntil image (fun _ => False) k s

/-- The leaf relation between the execution and its self-run. -/
def SelfRel (k : Nat) (e : Execution) (x : MachineState × ExecCost) : Prop :=
  e.exit = .unfinished →
    e.state = x.1 ∧ e.cycles = x.2.cycles ∧ e.compressions = x.2.blocks ∧ x.2.steps = k

theorem exec_self (image : Image) :
    ∀ (k : Nat) (s : MachineState),
      ExecSim (fun e x _ _ => SelfRel k e x) (Riscv.execute image k s) (selfRunC image k s)
  | 0, s => ExecSim.pure (by intro _; exact ⟨rfl, rfl, rfl, rfl⟩)
  | k + 1, s => by
    simp only [selfRunC, selfRunUntil, if_neg (fun h : False => h), Riscv.execute, hQuery]
    split
    next hf =>
      simp only [hf]
      exact ExecSim.pure (by unfold SelfRel; intro h; cases h)
    next hf =>
      simp only [hf]
      by_cases hc : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
      · simp only [hc, ite_true]
        refine ExecSim.query_bind fun v => ?_
        refine ExecSim.map_both (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES *
          (hashInput s).blocks) (hashInput s).blocks) _ (exec_self image k _) ?_
        rintro ex x _ _ r u
        obtain ⟨a, b, c, d⟩ := r u
        refine ⟨a, ?_, ?_, ?_⟩ <;> (simp only [Execution.charge, ExecCost.add, hashCost, b, c, d]; try omega)
      · simp only [hc, Bool.false_eq_true, ite_false]
        split
        · exact ExecSim.pure (by unfold SelfRel; intro h; split at h <;> cases h)
        · exact ExecSim.pure (by unfold SelfRel; intro h; cases h)
    next i hne hf =>
      simp only [hf]
      split
      next e =>
        simp only [e]
        exact ExecSim.pure (by unfold SelfRel; intro h; cases h)
      next t e =>
        simp only [e]
        refine ExecSim.map_both (fun r => r.charge (instructionCycles i) 0) _
          (exec_self image k t) ?_
        rintro ex x _ _ r u
        obtain ⟨a, b, c, d⟩ := r u
        refine ⟨a, ?_, ?_, ?_⟩ <;> (simp only [Execution.charge, ExecCost.add, stepCost, b, c, d]; try omega)

/-! ### Segments -/

/-- On every branch of the `i`-step self-run from `s`: exactly `i` steps, `j` cycles and `b`
blocks, ending in a state meeting `P`. Irreducible, so that unification never unfolds the
self-run. -/
@[irreducible] def Seg (image : Image) (s : MachineState) (i j b : Nat) (P : MachineState → Prop) : Prop :=
  PathInv (fun x : MachineState × ExecCost =>
    x.2.steps = i ∧ x.2.cycles = j ∧ x.2.blocks = b ∧ P x.1) (selfRunC image i s)

variable {image : Image} {s : MachineState}

/-- Any exact-cost simulation gives a segment. -/
theorem Seg.of_sim {α : Type} {ideal : OracleComp HashSpec α} {k j b : Nat}
    {P : MachineState → α → Prop}
    (run : SimRun image s ideal k (fun t a c => P t a ∧ c.steps = k ∧ c.cycles = j ∧ c.blocks = b)) :
    Seg image s k j b (fun t => ∃ a, P t a) := by
  unfold Seg
  have cut : ExecSim (fun e a _ _ => ∃ t, e = ⟨.unfinished, t, j, b⟩ ∧ P t a)
      (Riscv.execute image k s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run k le_rfl pure
    rintro t a c ⟨⟨post, hs, hc, hb⟩, -⟩ -
    rw [hs, Nat.sub_self, Riscv.execute]
    exact .pure ⟨t, by simp [Execution.charge, hc, hb], post⟩
  refine ExecSim.pathInv (ExecSim.couple cut (exec_self image k s)) ?_
  rintro ex x _ _ ⟨r, a, t, rfl, p⟩
  obtain ⟨e1, e2, e3, e4⟩ := r rfl
  exact ⟨e4, e2.symm, e3.symm, a, e1 ▸ p⟩

theorem Seg.mono {i j b : Nat} {P Q : MachineState → Prop} (h : Seg image s i j b P)
    (hPQ : ∀ t, P t → Q t) : Seg image s i j b Q := by
  unfold Seg at h ⊢
  exact PathInv.mono h fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, hPQ _ d⟩

theorem Seg.cast {i j b i' j' b' : Nat} {P : MachineState → Prop} (h : Seg image s i j b P)
    (hi : i = i') (hj : j = j') (hb : b = b') : Seg image s i' j' b' P := by
  subst hi hj hb; exact h

theorem Seg.zero {P : MachineState → Prop} (h : P s) : Seg image s 0 0 0 P := by
  unfold Seg
  exact ⟨rfl, rfl, rfl, h⟩

/-- Back to a simulation of the self-run. -/
theorem Seg.sim {i j b : Nat} {P : MachineState → Prop} (h : Seg image s i j b P) :
    SimRun image s (selfRunC image i s) i (fun t a c =>
      a = (t, c) ∧ c.steps = i ∧ c.cycles = j ∧ c.blocks = b ∧ P t) := by
  unfold Seg at h
  exact ((selfRunUntil_sim image _ i s).inv h).conseq le_rfl fun t a c ⟨e, q⟩ _ => by
    subst e; exact ⟨rfl, q⟩

theorem Seg.steps {k c : Nat} {t : MachineState} {P : MachineState → Prop}
    (st : Steps image s k c t) (ht : P t) : Seg image s k c 0 P :=
  (Seg.of_sim (P := fun t' (_ : Unit) => P t')
    ((SimRun.of_steps_val () st).conseq le_rfl fun _ _ _ ⟨e, _, ec⟩ _ => by
      subst e ec; exact ⟨ht, rfl, rfl, rfl⟩)).mono fun _ ⟨_, p⟩ => p

theorem Seg.call {P : MachineState → Prop} (hf : fetch image s = some (.base .ECALL))
    (h0 : s.getReg .x5 = 0#64) (hv : hashArgumentsValid s = true)
    (hP : ∀ v, P (writeHash s v)) :
    Seg image s 1 (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks P :=
  (Seg.of_sim (P := fun t (_ : BitVec 256) => P t)
    ((SimRun.of_hash hf h0 hv rfl).conseq le_rfl fun _ a _ ⟨e, ec⟩ _ => by
      subst e ec; exact ⟨hP a, rfl, rfl, rfl⟩)).mono fun _ ⟨_, p⟩ => p

theorem Seg.trans {i j b i' j' b' : Nat} {P Q : MachineState → Prop}
    (h₁ : Seg image s i j b P) (h₂ : ∀ t, P t → Seg image t i' j' b' Q) :
    Seg image s (i + i') (j + j') (b + b') Q := by
  have run := SimRun.bind (ideal₂ := fun a => selfRunC image i' a.1) (m₂ := i')
    (P₂ := fun _ _ _ u b c => b = (u, c) ∧ c.steps = i' ∧ c.cycles = j' ∧ c.blocks = b' ∧ Q u)
    h₁.sim (fun t a c ⟨e, _, _, _, p⟩ _ => by subst e; exact (h₂ t p).sim)
  refine (Seg.of_sim (P := fun u (_ : MachineState × ExecCost) => Q u)
    (run.conseq le_rfl ?_)).mono fun _ ⟨_, p⟩ => p
  rintro u _ c ⟨t, a, c₁, c₂, ⟨_, s1, y1, b1, _⟩, _, ⟨_, s2, y2, b2, q⟩, _, rfl⟩ _
  refine ⟨q, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

theorem Seg.steps_then {k c i j b : Nat} {t : MachineState} {P : MachineState → Prop}
    (st : Steps image s k c t) (h : Seg image t i j b P) : Seg image s (k + i) (c + j) b P :=
  ((Seg.steps (P := (· = t)) st rfl).trans fun _ e => by subst e; exact h).cast rfl rfl
    (Nat.zero_add b)

theorem Seg.then_steps {i j b k c : Nat} {P Q : MachineState → Prop} (h : Seg image s i j b P)
    (st : ∀ t, P t → ∃ u, Steps image t k c u ∧ Q u) : Seg image s (i + k) (j + c) b Q :=
  (h.trans (b' := 0) fun t ht => by
    obtain ⟨u, su, qu⟩ := st t ht
    exact Seg.steps su qu).cast rfl rfl (Nat.add_zero b)

theorem Seg.call_then {i j b : Nat} {P : MachineState → Prop}
    (hf : fetch image s = some (.base .ECALL)) (h0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (h : ∀ v, Seg image (writeHash s v) i j b P) :
    Seg image s (1 + i) (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + j)
      ((hashInput s).blocks + b) P :=
  (Seg.call (P := fun t => ∃ v, t = writeHash s v) hf h0 hv fun v => ⟨v, rfl⟩).trans
    fun _ ⟨v, e⟩ => by subst e; exact h v

end Alias29.U2752.KeygenPath
