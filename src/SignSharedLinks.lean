import Alias29SrVerified

/-! UNTESTED. `TreeCommon.links` specialized to the verified plan: `Shared` is discharged by
`sharedPhysical` for every key and attempt step, so `Links` at the candidate sign start for any
message needs only the exact `attempts` and `guard` premises, unchanged. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

theorem sign_links (sk : SecretKey) (msg : Message) (step : Picked → BitVec 256 → Loop.Body)
    (P : Picked → BitVec 256 → Loop.Guard)
    (attempts : ∀ v a, Loop.Implements ((plan sk step).step v a)
      (stream (initialState candidate .sign (sk, msg)) a) (P v a))
    (guard : ∀ v u, Pass (initialState candidate .sign (sk, msg)) u
        ((plan sk step).left v) ((plan sk step).right v) →
      Picked.At v u → ∀ t, Loaded (st10 u) t ((plan sk step).left v) ((plan sk step).right v) →
        ∀ a, P v a (done t a)) :
    Links (plan sk step) (initialState candidate .sign (sk, msg)) Picked.At P :=
  links (msg := msg) (sharedPhysical sk step) P attempts guard

#print axioms sign_links
end Alias29.Images.Tree
