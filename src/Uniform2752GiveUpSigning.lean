import SignRetryPrefix2752
import Uniform2752GiveUpReady

/-! Section 3.2. The signing instance of the give-up leaf: the `Signing` evidence of
`SignRetryPrefix2752` for the candidate job, from a `RunReach` whose `base` holds the key event
fixed and a `Gate` (family and fresh_visit asked only where the key event did not happen). It discharges `pool_in`, `covers`, `reads`, `access`, `ready`, `keep`, `moves` and `rates`.
What remains is `sep`, the cover of the sign run (`cover` of `Signing.joint`), `Loaded`, the layout
facts `len`, and the fields of `RunReach` and `Gate`. -/

namespace Uniform2752.GiveUp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The table: the seeded loop of the candidate, and the sign run with the key event. -/
def signDomain (sub : Submission) (sk : SecretKey) (m : Message) (lost : OracleComp HashSpec Bool)
    (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)) :
    Finset Query :=
  tableOf (initialState sub .sign (sk,m)) m mark visit ∪
    footprint (liftM (withKeyEvent lost (sub.run .sign (sk,m))) : OracleComp World _)

/-- The `Signing` evidence for the candidate job. -/
def signing
    (R : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m))
      mark visit)
    (G : Gate (initialState sub .sign (sk,m)) mark visit lost R.base R.foot)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ signDomain sub sk m lost mark visit,
        (⟨q, hq⟩ : signDomain sub sk m lost mark visit) ∈ R.base)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message (initialState sub .sign (sk,m)))) :
    Uniform2752.RetryPrefix.Signing sub sk m lost (job mark visit) (2^25) 26 where
  domain := signDomain sub sk m lost mark visit
  pool_in := fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  covers := Finset.subset_union_right
  sep := sep
  reads := fun h hl => G.family h hl
  access := (candidate_strong R G loaded).access
  ready := fun x hx =>
    readyStrong_start (initialState sub .sign (sk,m)) mark visit
      (fun x => evalWithAnswerFn (extend (signDomain sub sk m lost mark visit) ∅ x.1) lost = false)
      x hx
  keep := by
    intro x _ y same q hq
    have same' : Refresh.Free (lockedRun (initialState sub .sign (sk,m)) R.base R.foot [])
        (2^25) x y := same
    have kept : Refresh.Kept (lockedRun (initialState sub .sign (sk,m)) R.base R.foot []) q :=
      fun hq' => Set.mem_union_left _ (Set.mem_union_left _ (inBase q hq hq'))
    exact (same'.extend_eq kept).symm
  moves := moves_run (candidate_strong R G loaded) loaded
  rates := rates_run (candidate_strong R G loaded) loaded

#print axioms signing
end
end Uniform2752.GiveUp
