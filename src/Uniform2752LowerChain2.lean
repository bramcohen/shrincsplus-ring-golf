import Uniform2752LowerChain

/-! Statement and proofs; built by the lead before landing.

Repair of `second_of_three` (Uniform2752LowerChain). The landed file is untouched; `three_layers`, `ChainHyps`, `cascade'` and `opt_bind` are used as they are.

**What was wrong.** In `second_of_three` the entry set `E i x a`, the exits `Exit i x a` and the fuels `F` are fixed outside `hyp`, and depend only on `(i, x, a)` (and the layer). The result predicate inside `ChainHyps`
is `TreeCost .. ∧ TreeResult P q s n k i x pack z b`, which depends on the filter `s` and the counters `n`, `k` of each `Start`. The clauses of `ChainHyps` quantify over every state of `E i x a 0`, so two `Start`s that share `(i, x, a)`
and differ in `(s, n, k)` make `hyp` unsatisfiable (one state would need two different results).

**Can `Start` share `(i, x, a)` across counters?** Nothing in `Start P q s n k i x t` determines `(s, n, k)` from `(i, x)`: the counters advance with the attempts and the filter changes with them, while `i` (the position) and the
accepted word `x` are drawn from a finite set, so the same `(i, x)` (and the same answer `a`) can recur at different `(s, n, k)`. The statement therefore has to be read as "can share", and the choice below is the safe one.

**What is stated here.** `second_of_three'` has the same conclusion as `second_of_three` and the hypothesis `hyp'`: for each `Start` and state `u`, there EXIST the entry set `E`, the exits `Exit` and the fuels `F` (and the entry run `Steps` to `s₀ ∈ E 0`), chosen
for this `(s, n, k, i, x, t, a, u)`, with the chain hypotheses for the result predicate of that `Start`. `three_layers` applies unchanged.

**Joint satisfiability of `hyp'`.** For a given `Start` and `u`, the actual run from `u` enters the layer 0 at one state `s₀`, and each layer exits at one state. Take `E l` the singleton of the actual entry state of layer `l`
(`E 0 = {s₀}`), `Exit l` the actual exit relation of the layer run from it with the cost it spent, and `F l` the fuel of the layer run. Then each clause of `ChainHyps` is a statement about this one run, whose results `TreeCost` and
`TreeResult` for this `(s, n, k)` are what the layer specs give, so there is no clash between different `Start`s. The existential on `E`, `Exit`, `F` is what removes the dependence on `(i, x, a)` alone. -/
set_option autoImplicit false
set_option maxRecDepth 8000
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Digest Hot Loop Retry

/-- **The bridge to `second`**, with the entry set, the exits and the fuels chosen per `Start`. -/
theorem second_of_three' {A : Type} {P : Guard} {q : Word → Query} {pack : MachineState → Sig → Prop}
    {prepared : Word → Accepted → A → MachineState → Prop}
    {tree : Word → Accepted → A → OracleComp HashSpec Status}
    (prog : Word → Accepted → A → Nat → OracleComp HashSpec (Option LayerHit))
    (missB : Nat → Status) (wonF : LayerHit → LayerHit → LayerHit → Status)
    (treeEq : ∀ i x a, tree i x a = cascade' (prog i x a) missB wonF)
    (hyp : ∀ (s : Hot.Filter) (n k : Nat) (i : Word) (x : Accepted) (t : MachineState) (a : A) (u : MachineState),
      Start P q s n k i x t → prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n + 1) (k + 1) i u →
      ∃ (E : Nat → MachineState → Prop)
        (Exit : Nat → MachineState → MachineState → Option LayerHit → ExecCost → Prop) (F : Nat → Nat)
        (s₀ : MachineState) (k0 c0 : Nat), Steps Sign.image u k0 c0 s₀ ∧ E 0 s₀ ∧
        k0 + (F 0 + (F 1 + F 2)) ≤ treeFuel ∧
        ChainHyps (fun z b c => TreeCost ((ExecCost.mk k0 c0 0 0).add c) ∧ TreeResult P q s n k i x pack z b)
          (prog i x a) missB wonF E Exit F) :
    ∀ s n k i x t a u, Start P q s n k i x t →
      prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n + 1) (k + 1) i u →
      SimRun Sign.image u (tree i x a) treeFuel
        (fun z b c => TreeCost c ∧ TreeResult P q s n k i x pack z b) := by
  intro s n k i x t a u hS hp h5 hx1 hst
  obtain ⟨E, Exit, F, s₀, k0, c0, hsteps, hE, hfuel, ch⟩ := hyp s n k i x t a u hS hp h5 hx1 hst
  have core := three_layers ch s₀ hE
  rw [treeEq]
  refine (SimRun.steps_then hsteps core).conseq hfuel ?_
  rintro z b c ⟨c', hc', _, rfl⟩ _
  exact hc'

#print axioms second_of_three'

end Alias29.Images.FieldTree.Sr
