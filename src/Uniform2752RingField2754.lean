import Uniform2752RingConditions2754
import Alias29RingStage
import Alias29RingBridge
import Alias29JointFts
import Alias29PreLink

/-! Statement and proofs; built by the lead before landing.

The first field of the sign contract, `Contracts.first` (Alias29Attempt 62-65), for `Sign.image` and the guard `P2754 seed` (Uniform2752RingConditions2754).

**Quoted.**
* `Contracts.first` (Alias29Attempt 62): `∀ s n k i x t, Start P q s n k i x t → SimRun Sign.image (st240 t) (pre i x) preFuel (fun u a c => PreCost c ∧ match a with`
  `| none => ResultOf P q s n k i x u (.miss .leaf)`
  `| some b => u.pc = 5060#64 ∧ u.getReg .x16 = 1#64 ∧ State q s (n+1) (k+1) i (treeEntry u) ∧ prepared i x b (treeEntry u))`; `FirstField` below is this statement.
* `Ring.remainingWith` (Alias29RingBridge 19): `(driver : MsUFSpec) (g : Conditions seed P) (q) : Pre.Remaining (beginSearch seed) P q (Ready seed P q)`.
* `Pre.link` (Alias29PreLink 30) turns `g : ∀ u, P u → Inputs seed u`, `r : Remaining rem P q prepared`, `second` and `last` into `Contracts (stage seed rem) tree q P prepared pack`;
  its first field is `Pre.start` (PreInput 73) followed by `r`. `first_2754` re-does that part alone (so `second` and `last` are not needed).

**What `remainingWith` needs beyond `Conditions`:** only `driver : MsUFSpec` (Alias29JointContract 66). Main **proves** it, without hypotheses: `Sr.UO.msUF : MsUFSpec := msUF_of u2Spec`
(Alias29JointFts 129), `u2Spec` being the theorem of Alias29JointPhase 306; likewise `msU : MsUSpec` (Alias29JointTree 140). So `first_2754` has no named hypotheses at all.
(`MsUSpec` was a hypothesis only in `lower_search` of Uniform2752LowerCall, for modularity; it is available as the theorem `msU`.)

**Contracts side by side** (the sign contract `Contracts (stage seed (beginSearch seed)) tree q (P2754 seed) (Ready seed (P2754 seed) q) pack`):
* `first`: **this module**, `first_2754`, from `conditions_2754` and `msUF`; no type mismatch with the guard (`P2754 seed : Loop.Guard`).
* `second`: `second_of_three` (Uniform2752LowerChain): its hypothesis `hyp` (entry run to the layer-0 entry state, `E`, `ChainHyps`, the fuel bound) and `treeEq` (the tree program is `cascade'`)
  are what remain; `contracts_2754` below takes `second` as a named hypothesis.
* `last`: `PackOk pack` (Alias29Attempt 28): the run of `pack_sig`, at most 80000 steps, to the output; stated, not proved on main for the 2,754 image.

**What `Links` (Alias29SignExec 27) still needs after that:** `tree` (the top tree run `d.root`, `TreeCall`), `attempts : ∀ v a, Loop.Implements (d.step v a) (stream s a) (P v a)` (this is where `Contracts`
enters, via Alias29AttemptLink), and `guard : ∀ v u, Pass .. → top v u → ∀ t, Loaded (st10 u) t .. → ∀ a, P v a (done t a)`. For `guard` with `P v a := P2754 seed`:
`P2754_of_loaded` gives `P2754 seed t` from `SignEntry seed (st10 u)`; the step from `t` to `done t a` (the hash response of the loop: words below `4192` change)
needs `KeepsGuard seed done`, stated here: the seed words `0x10` and `0x18`, `dp` (table range at `65536` and above, kept by `Hot.responseFrame`) and `x2` (in `track`) survive `done`. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section

/-- `Contracts.first` (Alias29Attempt 62) for a given pre-program, guard and prepared predicate. -/
def FirstField {A : Type} (pre : Word → Accepted → OracleComp HashSpec (Option A)) (q : Word → Query) (P : Guard)
    (prepared : Word → Accepted → A → MachineState → Prop) : Prop :=
  ∀ s n k i x t, Start P q s n k i x t →
    SimRun Sign.image (st240 t) (pre i x) preFuel
      (fun u a c => PreCost c ∧ match a with
        | none => ResultOf P q s n k i x u (.miss .leaf)
        | some b => u.pc = 5060#64 ∧ u.getReg .x16 = 1#64 ∧ State q s (n+1) (k+1) i (treeEntry u) ∧ prepared i x b (treeEntry u))

/-- `FirstField` is the `first` field of `Contracts`. -/
theorem firstField_of_contracts {A : Type} {pre : Word → Accepted → OracleComp HashSpec (Option A)}
    {tree : Word → Accepted → A → OracleComp HashSpec Status} {q : Word → Query} {P : Guard}
    {prepared : Word → Accepted → A → MachineState → Prop} {pack : MachineState → Sig → Prop}
    (c : Contracts pre tree q P prepared pack) : FirstField pre q P prepared := c.first

/-- **`Contracts.first` for `Sign.image` and the guard `P2754 seed`.** -/
theorem first_2754 (seed : BitVec 128) (q : Word → Query) :
    FirstField (Pre.stage seed (beginSearch seed)) q (P2754 seed) (Ready seed (P2754 seed) q) := by
  have g := conditions_2754 seed
  have r := remainingWith FieldTree.Sr.UO.msUF g q
  intro s n k i x t h
  unfold Pre.stage
  refine SimRun.bind_flat (m₂ := preFuel-269000) (Pre.start h g.input) ?_
  intro v y d hd _
  refine (r s n k i x t h v y d hd).conseq le_rfl ?_
  rintro u a c ⟨hc, e⟩ _
  refine ⟨?_, e⟩
  have hh := hd.cost
  unfold Cost ORACLE_QUERY_RISCV_CYCLES at hh hc
  simp only [PreCost, ExecCost.add]
  omega

/-- **The whole sign contract**, with `second` and `last` as the named hypotheses. -/
theorem contracts_2754 (seed : BitVec 128) (q : Word → Query)
    {tree : Word → Accepted → _root_.Alias29.Images.Ring.Choice → OracleComp HashSpec Status} {pack : MachineState → Sig → Prop}
    (second : ∀ s n k i x t a u, Start (P2754 seed) q s n k i x t →
      Ready seed (P2754 seed) q i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
      State q s (n+1) (k+1) i u →
      SimRun Sign.image u (tree i x a) treeFuel
        (fun z b c => TreeCost c ∧ TreeResult (P2754 seed) q s n k i x pack z b))
    (last : PackOk pack) :
    Contracts (Pre.stage seed (beginSearch seed)) tree q (P2754 seed) (Ready seed (P2754 seed) q) pack :=
  Pre.link (conditions_2754 seed).input (remainingWith FieldTree.Sr.UO.msUF (conditions_2754 seed) q) second last

/-- The remaining fact for `Links.guard`: the guard survives a state change `f`, to be instantiated with `done` (the hash response of the attempt loop). -/
def KeepsGuard (seed : BitVec 128) (f : MachineState → BitVec 256 → MachineState) : Prop :=
  ∀ (t : MachineState) (a : BitVec 256), P2754 seed t → P2754 seed (f t a)

#print axioms first_2754
#print axioms contracts_2754

end
end Alias29.Images.Ring
