import Alias29SrVerified
import Alias29ColumnHandler
import Uniform2754LightScreenFirst

/-! UNTESTED. `ScreenFirst` for the physical signer, with the shared-tree premise discharged.

`Tree.links` builds `Links` from `Shared`, the attempts and the guard. For the physical plan `plan sk step`, `Shared` is `sharedPhysical`, proved for every `step`, so the
premise `Links` of `usedAt_eq_plan` is replaced by the other two, stated here exactly as `Tree.links` takes them: `attempts` (each attempt body `step v a` implements the stream of
the initial state with guard `P v a`) and `guard` (the guard holds after the loaded state, for every picked tree). In the public files no instantiation of these two for the signer was found:
`Contracts.implements` gives `attempts` from `Contracts` for a pair `pre`, `tree`, and `PreLink` builds `Contracts` for a staged `pre` under `PackOk`, but nothing ties these to
`step` of `plan sk step`. They remain premises, with the three-way shape of the statement unchanged. -/
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree.Sr Startup
noncomputable section

/-- UNTESTED. The calls charged to the physical signer are those of the physical plan program, given the attempts and the guard. -/
theorem usedAt_eq_physical (h : Hash) (sk : SecretKey) (msg : Message)
    (step : Picked → BitVec 256 → Loop.Body) (P : Picked → BitVec 256 → Loop.Guard)
    (attempts : ∀ v a, Loop.Implements (step v a)
      (stream (initialState candidate .sign (sk,msg)) a) (P v a))
    (guard : ∀ v u, Pass (initialState candidate .sign (sk,msg)) u
        ((plan sk step).left v) ((plan sk step).right v) → Picked.At v u → ∀ t,
      Loaded (st10 u) t ((plan sk step).left v) ((plan sk step).right v) →
        ∀ a, P v a (done t a)) :
    Short2755.Primary.RootGame.Alias29.External.Projection.usedAt h sk msg =
      hashCalls h ((plan sk step).program (initialState candidate .sign (sk,msg))) :=
  Startup.usedAt_eq_plan h sk msg (links (sharedPhysical sk step) P attempts guard)

#print axioms usedAt_eq_physical
end
end Alias29.Images.Tree
