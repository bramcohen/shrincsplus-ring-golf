import Uniform2752LowerReturn
import Alias29PreLink

/-! Statement and proofs; built by the lead before landing.

The three lower layers chained, and the bridge to the hypothesis `second` of `Pre.link` (Alias29PreLink 30; `Contracts.second`, Alias29Attempt 68-73).

**`ThreeLayers'` and what was added to `ThreeLayers` (Uniform2752LowerReturn), and why.** `ThreeLayers` is not provable as landed: its `runs` hypothesis gives each
layer a fuel `m` that exists separately for every entry state, but the second and third layers start from the exit states of the earlier ones, so their runs
need one fuel that is the same for all exit states (`SimRun.bind` takes a single `m₂`). `ThreeLayers'` therefore (1) fixes the fuels `F l` in advance
(`runs` gives `SimRun .. (F l)`), and concludes with the fuel `F 0 + (F 1 + F 2)`; (2) threads the cost: the layer predicate `Exit l s v r c` and the
result predicate `Result v b c` carry the `ExecCost`, with the costs added as `SimRun.bind` adds them, `c₀.add (c₁.add c₂)`, so that `TreeCost` can be read off;
(3) generalizes the win outcome from a constant `wonB` to `wonF r₀ r₁ r₂`, a function of the three layer hits (the signature depends on them); (4) states
the exits as separate named hypotheses, one per outcome. The definition `cascade'` replaces `cascade` accordingly. `Uniform2752LowerReturn` is unchanged.

* `three_layers`: `ThreeLayers'` is proved, with the helper `opt_bind` (one `SimRun.bind` on an `Option`-valued layer).
* `second_of_three`: the hypothesis `second` of `Pre.link` for `image = Sign.image`, from `ThreeLayers'`, `treeEq` (the ideal tree program is `cascade'`
  of the three layer programs), and, as explicit named hypotheses, the entry (`hyp`: from the state `u` at `Sign.PC_CODE_ht_sign` with `x1 = 5068`,
  a run `Steps` of `k0` steps to the entry state `s₀` of layer 0, the layer hypotheses `ChainHyps`, and `k0 + F 0 + F 1 + F 2 ≤ treeFuel`).
  What remains outside is inside `hyp`: the entry steps from 5060 via `enterTree` and the path opening (`hs_path`, `hs_pad`, `hs_again`, `ht_open3`),
  the padding, the exit at 5068, and the cost and result facts of the exits (`ChainHyps`), which the layer specs must supply. -/
set_option autoImplicit false
set_option maxRecDepth 8000
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Digest Hot Loop Retry

/-- A layer hit: the pair and the accepted word, as in `LowerReturned`. -/
abbrev LayerHit := (VT × VT) × BitVec 256

theorem execCost_add_zero (c : ExecCost) : c.add ⟨0, 0, 0, 0⟩ = c := by
  cases c
  simp [ExecCost.add]

/-- One `SimRun.bind` on an `Option`-valued first program, with the cost threaded. -/
theorem opt_bind {α β : Type} {s : MachineState} {x : OracleComp HashSpec (Option α)}
    {k : Option α → OracleComp HashSpec β} {n m : Nat}
    {P : MachineState → Option α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (hx : SimRun Sign.image s x n P)
    (hk : ∀ v r c, P v r c → c.steps ≤ n →
      SimRun Sign.image v (k r) m (fun w b d => Q w b (c.add d))) :
    SimRun Sign.image s (x >>= k) (n + m) Q := by
  refine SimRun.conseq (SimRun.bind (P₂ := fun t a c₁ u b c₂ => Q u b (c₁.add c₂)) hx
    (fun t a c₁ hp hs => hk t a c₁ hp hs)) le_rfl ?_
  rintro u b c ⟨t, a, c₁, c₂, _, _, h3, _, h5⟩ _
  rw [h5]
  exact h3

/-- The three layer programs in sequence: a layer that finds nothing ends the tree with a miss at that layer, three hits give the win. -/
def cascade' {β : Type} (prog : Nat → OracleComp HashSpec (Option LayerHit)) (missB : Nat → β)
    (wonF : LayerHit → LayerHit → LayerHit → β) : OracleComp HashSpec β :=
  prog 0 >>= fun r0 => match r0 with
    | none => pure (missB 0)
    | some a => prog 1 >>= fun r1 => match r1 with
      | none => pure (missB 1)
      | some b => prog 2 >>= fun r2 => match r2 with
        | none => pure (missB 2)
        | some c => pure (wonF a b c)

/-- The named hypotheses of the chain: `runs` (each layer, from an entry state, a `SimRun` of fuel `F l` with `Exit l s v r c`), `glue` (a hit's exit state is the
next layer's entry state), and the exits: a miss at layer `l`, and three hits, give the result `Result` with the summed cost. -/
def ChainHyps {β : Type} (Result : MachineState → β → ExecCost → Prop)
    (prog : Nat → OracleComp HashSpec (Option LayerHit)) (missB : Nat → β) (wonF : LayerHit → LayerHit → LayerHit → β)
    (E : Nat → MachineState → Prop)
    (Exit : Nat → MachineState → MachineState → Option LayerHit → ExecCost → Prop) (F : Nat → Nat) : Prop :=
  (∀ l, l < 3 → ∀ s, E l s → SimRun Sign.image s (prog l) (F l) (fun v r c => Exit l s v r c)) ∧
  (∀ l, l < 2 → ∀ s v r c, E l s → Exit l s v (some r) c → c.steps ≤ F l → E (l + 1) v) ∧
  (∀ s v c, E 0 s → Exit 0 s v none c → c.steps ≤ F 0 → Result v (missB 0) c) ∧
  (∀ s v₀ v c₀ c r₀, E 0 s → Exit 0 s v₀ (some r₀) c₀ → c₀.steps ≤ F 0 →
    Exit 1 v₀ v none c → c.steps ≤ F 1 → Result v (missB 1) (c₀.add c)) ∧
  (∀ s v₀ v₁ v c₀ c₁ c r₀ r₁, E 0 s → Exit 0 s v₀ (some r₀) c₀ → c₀.steps ≤ F 0 →
    Exit 1 v₀ v₁ (some r₁) c₁ → c₁.steps ≤ F 1 → Exit 2 v₁ v none c → c.steps ≤ F 2 →
    Result v (missB 2) (c₀.add (c₁.add c))) ∧
  (∀ s v₀ v₁ v₂ c₀ c₁ c₂ r₀ r₁ r₂, E 0 s → Exit 0 s v₀ (some r₀) c₀ → c₀.steps ≤ F 0 →
    Exit 1 v₀ v₁ (some r₁) c₁ → c₁.steps ≤ F 1 → Exit 2 v₁ v₂ (some r₂) c₂ → c₂.steps ≤ F 2 →
    Result v₂ (wonF r₀ r₁ r₂) (c₀.add (c₁.add c₂)))

/-- **Three layers**: from an entry state of layer 0, the cascade of the three layer programs has a `SimRun` of fuel `F 0 + (F 1 + F 2)` with the result. -/
def ThreeLayers' {β : Type} (Result : MachineState → β → ExecCost → Prop)
    (prog : Nat → OracleComp HashSpec (Option LayerHit)) (missB : Nat → β) (wonF : LayerHit → LayerHit → LayerHit → β)
    (E : Nat → MachineState → Prop)
    (Exit : Nat → MachineState → MachineState → Option LayerHit → ExecCost → Prop) (F : Nat → Nat) : Prop :=
  ChainHyps Result prog missB wonF E Exit F →
    ∀ s, E 0 s → SimRun Sign.image s (cascade' prog missB wonF) (F 0 + (F 1 + F 2)) (fun v b c => Result v b c)

theorem three_layers {β : Type} {Result : MachineState → β → ExecCost → Prop}
    {prog : Nat → OracleComp HashSpec (Option LayerHit)} {missB : Nat → β} {wonF : LayerHit → LayerHit → LayerHit → β}
    {E : Nat → MachineState → Prop}
    {Exit : Nat → MachineState → MachineState → Option LayerHit → ExecCost → Prop} {F : Nat → Nat} :
    ThreeLayers' Result prog missB wonF E Exit F := by
  rintro ⟨runs, glue, m0, m1, m2, won⟩ s hs
  unfold cascade'
  refine opt_bind (runs 0 (by omega) s hs) ?_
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
    have e1 := glue 0 (by omega) s v₀ a c₀ hs h0 hc0
    refine opt_bind (Q := fun w b d => Result w b (c₀.add d)) (runs 1 (by omega) v₀ e1) ?_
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
      have e2 := glue 1 (by omega) v₀ v₁ b c₁ e1 h1 hc1
      refine SimRun.conseq (opt_bind (m := 0) (Q := fun w b' d => Result w b' (c₀.add (c₁.add d)))
        (runs 2 (by omega) v₁ e2) ?_) (by omega) (fun _ _ _ h _ => h)
      intro v₂ r₂ c₂ h2 hc2
      cases r₂ with
      | none =>
        dsimp only
        refine SimRun.of_steps_val (missB 2) (Steps.refl v₂) |>.conseq (le_refl _) ?_
        rintro t a' c ⟨ht, rfl, rfl⟩ _
        simp only [ht, execCost_add_zero]
        exact m2 s v₀ v₁ v₂ c₀ c₁ c₂ a b hs h0 hc0 h1 hc1 h2 hc2
      | some c' =>
        dsimp only
        refine SimRun.of_steps_val (wonF a b c') (Steps.refl v₂) |>.conseq (le_refl _) ?_
        rintro t a' c ⟨ht, rfl, rfl⟩ _
        simp only [ht, execCost_add_zero]
        exact won s v₀ v₁ v₂ c₀ c₁ c₂ a b c' hs h0 hc0 h1 hc1 h2 hc2

/-- **The bridge to `second`** (the hypothesis of `Pre.link`, Alias29PreLink 30; `Contracts.second`, Alias29Attempt 68-73), for `image = Sign.image`.
The ideal tree program is the cascade (`treeEq`); the entry, the layer hypotheses and the fuel bound are the named hypothesis `hyp`. -/
theorem second_of_three {A : Type} {P : Guard} {q : Word → Query} {pack : MachineState → Sig → Prop}
    {prepared : Word → Accepted → A → MachineState → Prop}
    {tree : Word → Accepted → A → OracleComp HashSpec Status}
    (prog : Word → Accepted → A → Nat → OracleComp HashSpec (Option LayerHit))
    (missB : Nat → Status) (wonF : LayerHit → LayerHit → LayerHit → Status)
    (treeEq : ∀ i x a, tree i x a = cascade' (prog i x a) missB wonF)
    (E : Word → Accepted → A → Nat → MachineState → Prop)
    (Exit : Word → Accepted → A → Nat → MachineState → MachineState → Option LayerHit → ExecCost → Prop)
    (F : Nat → Nat)
    (hyp : ∀ (s : Hot.Filter) (n k : Nat) (i : Word) (x : Accepted) (t : MachineState) (a : A) (u : MachineState),
      Start P q s n k i x t → prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n + 1) (k + 1) i u →
      ∃ (s₀ : MachineState) (k0 c0 : Nat), Steps Sign.image u k0 c0 s₀ ∧ E i x a 0 s₀ ∧
        k0 + (F 0 + (F 1 + F 2)) ≤ treeFuel ∧
        ChainHyps (fun z b c => TreeCost ((ExecCost.mk k0 c0 0 0).add c) ∧ TreeResult P q s n k i x pack z b)
          (prog i x a) missB wonF (E i x a) (Exit i x a) F) :
    ∀ s n k i x t a u, Start P q s n k i x t →
      prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n + 1) (k + 1) i u →
      SimRun Sign.image u (tree i x a) treeFuel
        (fun z b c => TreeCost c ∧ TreeResult P q s n k i x pack z b) := by
  intro s n k i x t a u hS hp h5 hx1 hst
  obtain ⟨s₀, k0, c0, hsteps, hE, hfuel, ch⟩ := hyp s n k i x t a u hS hp h5 hx1 hst
  have core := three_layers ch s₀ hE
  rw [treeEq]
  refine (SimRun.steps_then hsteps core).conseq hfuel ?_
  rintro z b c ⟨c', hc', _, rfl⟩ _
  exact hc'

#print axioms opt_bind
#print axioms three_layers
#print axioms second_of_three

end Alias29.Images.FieldTree.Sr
