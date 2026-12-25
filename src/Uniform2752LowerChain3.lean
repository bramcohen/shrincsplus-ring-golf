import Uniform2752LowerChain

/-! Statement and proofs; built by the lead before landing.

Continuation of `Uniform2752LowerChain2` (landed, untouched): the tree program in which layer `l + 1` may depend on the hits of the earlier layers, and the witness for the chain hypotheses.

**Correction to the satisfiability paragraph of `Uniform2752LowerChain2`.** That header takes `E l` the singleton of the actual entry state of layer `l`. For `l >= 1` this is wrong: the run of layer 0 covers every hash path
(`runs 0` is a `SimRun`, whose outcomes are all the exits), and the exits differ in state and in hit. The witness is: `E 0 := {s₀}`; `Exit l` the exit relation of the layer run (every exit within the fuel `F l`);
`E 1 := {v | ∃ v₀ r c, Exit 0 s₀ v (some r) c ∧ c.steps ≤ F 0}` (the set of hit-exits of layer 0), and `E 2` likewise from the exits of layer 1 started in `E 1`. The glue clause of `ChainHyps` is then true by the definition of `E (l+1)`,
and `runs l` holds for every state of `E l` because the layer spec (`lower_layer'` / `lower_layer''`) is stated for every entry state.

**The question of the earlier hits.** `cascade'` gives `prog 1` and `prog 2` no argument for the hits `r₀`, `r₁`. The layer spec takes `tree tr lf cr nds` as arguments (`LowerEntry`, `MsUPre`), so a layer program may depend on the earlier hits through
the node list `nds`, the leaf `lf` and the carry `cr`; the ideal tree program is the parameter `tree` of `contracts_2754` and is not defined on main, so whether the real one does is not fixed by any file here. The statement below does not need to decide it:
`cascade''` takes `p1 : LayerHit → ..` and `p2 : LayerHit → LayerHit → ..`, and `cascade_const` shows that `cascade'` is the case that ignores the hits (`p1 := fun _ => prog 1`, `p2 := fun _ _ => prog 2`).

**What is stated here.**
* `cascade''` (above), `cascade_const`.
* `ChainHyps''`: the clauses of `ChainHyps` with the entry sets `E1 a`, `E2 a b` and the exits `X1 a`, `X2 a b` indexed by the earlier hits.
* `three_layers''`: from `E0 s`, the cascade has a `SimRun` of fuel `F0 + (F1 + F2)` with the result; the proof is the one of `three_layers` with the hits passed on.
* `second_of_three''`: the bridge to `Contracts.second` (as `second_of_three'`), with `E0, E1, E2, X0, X1, X2, F0, F1, F2` existential inside `hyp`, per `Start`.

**Joint satisfiability of `hyp`.** For a `Start` and `u`: `s₀` the state after the entry run; `E0 := (· = s₀)`; `X0 s` the exit relation of the run `runs0`; `E1 a v := ∃ c, X0 s₀ v (some a) c ∧ c.steps ≤ F0`; `X1 a` the exit relation of the run of `p1 a`
from a state of `E1 a`, and `E2 a b v := ∃ v₁ c, E1 a v₁ ∧ X1 a v₁ v (some b) c ∧ c.steps ≤ F1`; the glue clauses are then definitions, the miss and win clauses are the facts that the layer exits give for the same `(s, n, k)`, as in `Uniform2752LowerChain2`. -/
set_option autoImplicit false
set_option maxRecDepth 8000
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Digest Hot Loop Retry

/-- The tree program with the hits passed to the later layers. -/
def cascade'' {β : Type} (p0 : OracleComp HashSpec (Option LayerHit))
    (p1 : LayerHit → OracleComp HashSpec (Option LayerHit))
    (p2 : LayerHit → LayerHit → OracleComp HashSpec (Option LayerHit)) (missB : Nat → β)
    (wonF : LayerHit → LayerHit → LayerHit → β) : OracleComp HashSpec β :=
  p0 >>= fun r0 => match r0 with
    | none => pure (missB 0)
    | some a => p1 a >>= fun r1 => match r1 with
      | none => pure (missB 1)
      | some b => p2 a b >>= fun r2 => match r2 with
        | none => pure (missB 2)
        | some c => pure (wonF a b c)

/-- `cascade'` is the case that ignores the hits. -/
theorem cascade_const {β : Type} (prog : Nat → OracleComp HashSpec (Option LayerHit)) (missB : Nat → β)
    (wonF : LayerHit → LayerHit → LayerHit → β) :
    cascade'' (prog 0) (fun _ => prog 1) (fun _ _ => prog 2) missB wonF = cascade' prog missB wonF := rfl

/-- The chain hypotheses, with the entry sets and exits of layers 1 and 2 indexed by the earlier hits. -/
def ChainHyps'' {β : Type} (Result : MachineState → β → ExecCost → Prop)
    (p0 : OracleComp HashSpec (Option LayerHit))
    (p1 : LayerHit → OracleComp HashSpec (Option LayerHit))
    (p2 : LayerHit → LayerHit → OracleComp HashSpec (Option LayerHit))
    (missB : Nat → β) (wonF : LayerHit → LayerHit → LayerHit → β)
    (E0 : MachineState → Prop) (E1 : LayerHit → MachineState → Prop) (E2 : LayerHit → LayerHit → MachineState → Prop)
    (X0 : MachineState → MachineState → Option LayerHit → ExecCost → Prop)
    (X1 : LayerHit → MachineState → MachineState → Option LayerHit → ExecCost → Prop)
    (X2 : LayerHit → LayerHit → MachineState → MachineState → Option LayerHit → ExecCost → Prop)
    (F0 F1 F2 : Nat) : Prop :=
  (∀ s, E0 s → SimRun Sign.image s p0 F0 (fun v r c => X0 s v r c)) ∧
  (∀ a s, E1 a s → SimRun Sign.image s (p1 a) F1 (fun v r c => X1 a s v r c)) ∧
  (∀ a b s, E2 a b s → SimRun Sign.image s (p2 a b) F2 (fun v r c => X2 a b s v r c)) ∧
  (∀ s v a c, E0 s → X0 s v (some a) c → c.steps ≤ F0 → E1 a v) ∧
  (∀ a s v b c, E1 a s → X1 a s v (some b) c → c.steps ≤ F1 → E2 a b v) ∧
  (∀ s v c, E0 s → X0 s v none c → c.steps ≤ F0 → Result v (missB 0) c) ∧
  (∀ s v₀ v c₀ c a, E0 s → X0 s v₀ (some a) c₀ → c₀.steps ≤ F0 →
    X1 a v₀ v none c → c.steps ≤ F1 → Result v (missB 1) (c₀.add c)) ∧
  (∀ s v₀ v₁ v c₀ c₁ c a b, E0 s → X0 s v₀ (some a) c₀ → c₀.steps ≤ F0 →
    X1 a v₀ v₁ (some b) c₁ → c₁.steps ≤ F1 → X2 a b v₁ v none c → c.steps ≤ F2 →
    Result v (missB 2) (c₀.add (c₁.add c))) ∧
  (∀ s v₀ v₁ v₂ c₀ c₁ c₂ a b d, E0 s → X0 s v₀ (some a) c₀ → c₀.steps ≤ F0 →
    X1 a v₀ v₁ (some b) c₁ → c₁.steps ≤ F1 → X2 a b v₁ v₂ (some d) c₂ → c₂.steps ≤ F2 →
    Result v₂ (wonF a b d) (c₀.add (c₁.add c₂)))

/-- **Three layers**, the later layers taking the earlier hits. -/
theorem three_layers'' {β : Type} {Result : MachineState → β → ExecCost → Prop}
    {p0 : OracleComp HashSpec (Option LayerHit)}
    {p1 : LayerHit → OracleComp HashSpec (Option LayerHit)}
    {p2 : LayerHit → LayerHit → OracleComp HashSpec (Option LayerHit)}
    {missB : Nat → β} {wonF : LayerHit → LayerHit → LayerHit → β}
    {E0 : MachineState → Prop} {E1 : LayerHit → MachineState → Prop} {E2 : LayerHit → LayerHit → MachineState → Prop}
    {X0 : MachineState → MachineState → Option LayerHit → ExecCost → Prop}
    {X1 : LayerHit → MachineState → MachineState → Option LayerHit → ExecCost → Prop}
    {X2 : LayerHit → LayerHit → MachineState → MachineState → Option LayerHit → ExecCost → Prop}
    {F0 F1 F2 : Nat}
    (ch : ChainHyps'' Result p0 p1 p2 missB wonF E0 E1 E2 X0 X1 X2 F0 F1 F2) :
    ∀ s, E0 s → SimRun Sign.image s (cascade'' p0 p1 p2 missB wonF) (F0 + (F1 + F2)) (fun v b c => Result v b c) := by
  obtain ⟨runs0, runs1, runs2, glue0, glue1, m0, m1, m2, won⟩ := ch
  intro s hs
  unfold cascade''
  refine opt_bind (runs0 s hs) ?_
  intro v₀ r₀ c₀ h0 hc0
  cases r₀ with
  | none =>
    dsimp only
    refine SimRun.conseq (SimRun.of_steps_val (missB 0) (Steps.refl v₀)) (Nat.zero_le _) ?_
    rintro t a c ⟨ht, rfl, rfl⟩ _
    simp only [ht, execCost_add_zero]
    exact m0 s v₀ c₀ hs h0 hc0
  | some a =>
    dsimp only
    have e1 := glue0 s v₀ a c₀ hs h0 hc0
    refine opt_bind (Q := fun w b d => Result w b (c₀.add d)) (runs1 a v₀ e1) ?_
    intro v₁ r₁ c₁ h1 hc1
    cases r₁ with
    | none =>
      dsimp only
      refine SimRun.conseq (SimRun.of_steps_val (missB 1) (Steps.refl v₁)) (Nat.zero_le _) ?_
      rintro t a' c ⟨ht, rfl, rfl⟩ _
      simp only [ht, execCost_add_zero]
      exact m1 s v₀ v₁ c₀ c₁ a hs h0 hc0 h1 hc1
    | some b =>
      dsimp only
      have e2 := glue1 a v₀ v₁ b c₁ e1 h1 hc1
      refine SimRun.conseq (opt_bind (m := 0) (Q := fun w b' d => Result w b' (c₀.add (c₁.add d)))
        (runs2 a b v₁ e2) ?_) (by omega) (fun _ _ _ h _ => h)
      intro v₂ r₂ c₂ h2 hc2
      cases r₂ with
      | none =>
        dsimp only
        refine SimRun.of_steps_val (missB 2) (Steps.refl v₂) |>.conseq (le_refl _) ?_
        rintro t a' c ⟨ht, rfl, rfl⟩ _
        simp only [ht, execCost_add_zero]
        exact m2 s v₀ v₁ v₂ c₀ c₁ c₂ a b hs h0 hc0 h1 hc1 h2 hc2
      | some d =>
        dsimp only
        refine SimRun.of_steps_val (wonF a b d) (Steps.refl v₂) |>.conseq (le_refl _) ?_
        rintro t a' c ⟨ht, rfl, rfl⟩ _
        simp only [ht, execCost_add_zero]
        exact won s v₀ v₁ v₂ c₀ c₁ c₂ a b d hs h0 hc0 h1 hc1 h2 hc2

/-- **The bridge to `second`**, the layer programs taking the earlier hits. -/
theorem second_of_three'' {A : Type} {P : Guard} {q : Word → Query} {pack : MachineState → Sig → Prop}
    {prepared : Word → Accepted → A → MachineState → Prop}
    {tree : Word → Accepted → A → OracleComp HashSpec Status}
    (p0 : Word → Accepted → A → OracleComp HashSpec (Option LayerHit))
    (p1 : Word → Accepted → A → LayerHit → OracleComp HashSpec (Option LayerHit))
    (p2 : Word → Accepted → A → LayerHit → LayerHit → OracleComp HashSpec (Option LayerHit))
    (missB : Nat → Status) (wonF : LayerHit → LayerHit → LayerHit → Status)
    (treeEq : ∀ i x a, tree i x a = cascade'' (p0 i x a) (p1 i x a) (p2 i x a) missB wonF)
    (hyp : ∀ (s : Hot.Filter) (n k : Nat) (i : Word) (x : Accepted) (t : MachineState) (a : A) (u : MachineState),
      Start P q s n k i x t → prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n + 1) (k + 1) i u →
      ∃ (E0 : MachineState → Prop) (E1 : LayerHit → MachineState → Prop) (E2 : LayerHit → LayerHit → MachineState → Prop)
        (X0 : MachineState → MachineState → Option LayerHit → ExecCost → Prop)
        (X1 : LayerHit → MachineState → MachineState → Option LayerHit → ExecCost → Prop)
        (X2 : LayerHit → LayerHit → MachineState → MachineState → Option LayerHit → ExecCost → Prop)
        (F0 F1 F2 : Nat) (s₀ : MachineState) (k0 c0 : Nat), Steps Sign.image u k0 c0 s₀ ∧ E0 s₀ ∧
        k0 + (F0 + (F1 + F2)) ≤ treeFuel ∧
        ChainHyps'' (fun z b c => TreeCost ((ExecCost.mk k0 c0 0 0).add c) ∧ TreeResult P q s n k i x pack z b)
          (p0 i x a) (p1 i x a) (p2 i x a) missB wonF E0 E1 E2 X0 X1 X2 F0 F1 F2) :
    ∀ s n k i x t a u, Start P q s n k i x t →
      prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n + 1) (k + 1) i u →
      SimRun Sign.image u (tree i x a) treeFuel
        (fun z b c => TreeCost c ∧ TreeResult P q s n k i x pack z b) := by
  intro s n k i x t a u hS hp h5 hx1 hst
  obtain ⟨E0, E1, E2, X0, X1, X2, F0, F1, F2, s₀, k0, c0, hsteps, hE, hfuel, ch⟩ := hyp s n k i x t a u hS hp h5 hx1 hst
  have core := three_layers'' ch s₀ hE
  rw [treeEq]
  refine (SimRun.steps_then hsteps core).conseq hfuel ?_
  rintro z b c ⟨c', hc', _, rfl⟩ _
  exact hc'

#print axioms cascade_const
#print axioms three_layers''
#print axioms second_of_three''

end Alias29.Images.FieldTree.Sr
