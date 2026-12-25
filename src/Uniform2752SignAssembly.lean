import Alias29SrVerified
import Alias29SignPhysical
import Uniform2752SeedAtStart

/-! Statement and proofs; built by the lead before landing.

The 2,754 sign theorem from what is on main: the three fields of `Startup.Links` (Alias29SignExec 27) for the concrete objects, and `Startup.run` (Alias29SignPhysical 29) applied to them.
The hypotheses are exactly `second` (as the Prop `Second`) and `PackOk pack`, with the ideal tree program `T` and the packing relation `pack` as parameters.

**The concrete objects.**
* The plan: `Tree.plan sk step` (Alias29SrResult 22, `Picked` the top-tree result) with `step v a := dispatch (Pre.stage seed (beginSearch seed)) (T v a)` (`stepOf`), `seed := Tree.seedOf sk`; `planOf sk T`.
* `Links.tree`: `Tree.links'` (Uniform2752TopExit) for `Shared'`, which is `Tree.sharedWithSearch'` for `Tree.concreteSearch` (Alias29SrOuter 41) with `Tree.engines` (Alias29SrVerified 12, proved), `ctx := Picked.At`, `top := Tree.Top' Picked.At`.
* `Links.attempts`: for each `(v, a)`, `Contracts.implements` of `contracts_2754 seed (Startup.stream s a) second last` (Uniform2752RingField2754 82), `q := Startup.stream s a`, `P := P2754 seed`.
* `Links.guard`: `guard_2754` (Uniform2752GuardAtAttempt) with `entry_2754` from `Tree.signEntry_start` (Uniform2752SeedAtStart: no named hypothesis) and `Tree.topExit_2754` (Uniform2752TopExit).
* `links_2754`: `Startup.Links (planOf sk T) s (Tree.Top' Picked.At) (fun _ _ => P2754 seed)` at `s := initialState candidate .sign (sk, msg)`.
* `sign_2754`: `Startup.run (links_2754 ..) oracle`: the six facts of `Startup.run` (output, compressions, hash calls, the compression and cycle bounds, `cycles < CYCLE_LIMIT`) for the plan `planOf sk T`.

**What the hypotheses say.** `Second sk msg T pack` is `Contracts.second` (Alias29Attempt 69) for `P := P2754 seed`, `q := Startup.stream s a`, `prepared := Ready seed (P2754 seed) q`, quantified over the top-tree result `v` and the
hash response `a` (the attempts are indexed by them). `PackOk pack` is as on main. Nothing else is assumed: no `Engines`, no seed fact, no `TopExit`.

**Discharging `Second`** (not done here). `second_of_three''` (Uniform2752LowerChain3) gives `Second` for `T v a i x c := cascade'' (p0 ..) (p1 ..) (p2 ..) missB wonF` from `hyp`. Two points for that step.
(a) `TreeResult` has the outcome `.stop` (`x10 = 4`). A per-layer hit-or-miss result produces it only as `missB l = .stop`: a stop after earlier hits is not expressible by `cascade''`; `missB` and `wonF` stay parameters.
(b) `ChainHyps''` puts `TreeCost` inside `Result` on the summed cost `(k0, c0, 0, 0) + c₀ + c₁ + c₂`. So `X l .. v r c` must carry, besides `c.steps ≤ F l` (which `SimRun` gives), a cost record of the layer with `c.calls ≤ c.blocks`, `c.blocks ≤ B l`,
`c.cycles ≤ 130 * c.blocks + Y l` (the search gives `Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).hard)` in `MsUPost`, the call and return runs add cycles and no blocks), with `B 0 + B 1 + B 2 ≤ 5798309` and
`c0 + Y 0 + Y 1 + Y 2 ≤ 785376754` for the entry run of `c0` cycles; then `TreeCost` follows by `omega`.

**Joint satisfiability.** `Second` is the hypothesis of `contracts_2754` for every `(v, a)`; `links_2754` adds nothing to it. The conclusion of `sign_2754` is a fact about the plan `planOf sk T` that holds whenever `Second` and `PackOk` do; both are
instantiated by the real tree program once its layer specs are discharged. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
open ShrincsGolfCandidate.S2795.Scheme
open Digest Loop Retry FieldTree.Sr
noncomputable section

/-- The ideal tree program of an attempt, a parameter: it may depend on the top-tree result `v` and the hash response `a`. -/
abbrev TreeFam := Alias29.Images.Tree.Picked → BitVec 256 → Word → Accepted → Choice → OracleComp HashSpec Status

/-- The step of the plan: the pre-search, then the tree program. -/
def stepOf (sk : SecretKey) (T : TreeFam) : Alias29.Images.Tree.Picked → BitVec 256 → Loop.Body :=
  fun v a => dispatch (Pre.stage (Alias29.Images.Tree.seedOf sk) (beginSearch (Alias29.Images.Tree.seedOf sk))) (T v a)

/-- The plan of the 2,754 sign. -/
def planOf (sk : SecretKey) (T : TreeFam) : Startup.Plan Alias29.Images.Tree.Picked :=
  Alias29.Images.Tree.plan sk (stepOf sk T)

/-- **`Contracts.second`** for the guard `P2754 seed`, for every top-tree result and hash response. -/
def Second (sk : SecretKey) (msg : Message) (T : TreeFam) (pack : MachineState → Sig → Prop) : Prop :=
  ∀ (v : Alias29.Images.Tree.Picked) (a : BitVec 256) (s : Hot.Filter) (n k : Nat) (i : Word) (x : Accepted)
    (t : MachineState) (c : Choice) (u : MachineState),
    Start (P2754 (Alias29.Images.Tree.seedOf sk)) (Startup.stream (initialState candidate .sign (sk, msg)) a) s n k i x t →
    Ready (Alias29.Images.Tree.seedOf sk) (P2754 (Alias29.Images.Tree.seedOf sk)) (Startup.stream (initialState candidate .sign (sk, msg)) a) i x c u →
    u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
    State (Startup.stream (initialState candidate .sign (sk, msg)) a) s (n + 1) (k + 1) i u →
    SimRun Sign.image u (T v a i x c) treeFuel
      (fun z b cst => TreeCost cst ∧ TreeResult (P2754 (Alias29.Images.Tree.seedOf sk))
        (Startup.stream (initialState candidate .sign (sk, msg)) a) s n k i x pack z b)

/-- **The three fields of `Links`** for the concrete objects. -/
theorem links_2754 (sk : SecretKey) (msg : Message) (T : TreeFam) (pack : MachineState → Sig → Prop)
    (second : Second sk msg T pack) (last : PackOk pack) :
    Startup.Links (planOf sk T) (initialState candidate .sign (sk, msg))
      (Alias29.Images.Tree.Top' Alias29.Images.Tree.Picked.At) (fun _ _ => P2754 (Alias29.Images.Tree.seedOf sk)) := by
  have sh : Alias29.Images.Tree.Shared' (planOf sk T) Alias29.Images.Tree.Picked.At sk :=
    Alias29.Images.Tree.sharedWithSearch' (find := Alias29.Images.Tree.searchTop)
      (fun m => Alias29.Images.Tree.concreteSearch sk (stepOf sk T) (Alias29.Images.Tree.engines m)) rfl
  refine Alias29.Images.Tree.links' sh (fun _ _ => P2754 (Alias29.Images.Tree.seedOf sk)) ?_ ?_
  · exact fun v a => (contracts_2754 (Alias29.Images.Tree.seedOf sk) (Startup.stream (initialState candidate .sign (sk, msg)) a)
      (second v a) last).implements
  · exact guard_2754 (Alias29.Images.Tree.seedOf sk) (planOf sk T)
      (entry_2754 (Alias29.Images.Tree.seedOf sk) (planOf sk T) (Alias29.Images.Tree.signEntry_start sk msg)
        (Alias29.Images.Tree.topExit_2754 sk msg))

#print axioms links_2754

end
end Alias29.Images.Ring

namespace Alias29.Images.Startup
open OracleComp OracleSpec ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section

/-- **The 2,754 sign theorem**, with `second` and `PackOk` as its hypotheses. -/
theorem sign_2754 (sk : SecretKey) (msg : Message) (T : Ring.TreeFam) (pack : MachineState → Loop.Sig → Prop)
    (second : Ring.Second sk msg T pack) (last : Loop.PackOk pack) (oracle : Hash) :
    let actual := evalWithAnswerFn oracle (candidate.run .sign (sk, msg))
    let ideal := (Ring.planOf sk T).program (initialState candidate .sign (sk, msg))
    actual.output = evalWithAnswerFn oracle ideal ∧
    actual.compressions = compBlocks oracle ideal ∧
    hashCalls oracle ideal ≤ actual.compressions ∧ actual.compressions ≤ 491160 + 2 ^ 26 + 26 * 7431667 ∧
    actual.cycles ≤ 130 * actual.compressions + 104772528 + 118 * 2 ^ 26 + 26 * 992066495 ∧
    actual.cycles < CYCLE_LIMIT :=
  run (Ring.links_2754 sk msg T pack second last) oracle

#print axioms sign_2754

end
end Alias29.Images.Startup
