import Uniform2752GiveUpReady

/-! DRAFT, not compiled (no toolchain). `Gate.sep` and `Gate.inBase` for an arbitrary key event
`lost` (not only `pure false`).

Both fields only talk about `footprint (liftM lost)`. They follow from three facts about a set
`keyQ` of query coordinates, packaged as `LostSpec`:

* `foot_sub`  the footprint of `lost` lies in `keyQ`          (IMAGE/KEY ANALYSIS: what `lost` reads);
* `apart`     `keyQ` misses the message family `message s`   (IMAGE/KEY ANALYSIS: key words vs the
                                                               salted message words of the loop);
* `held`      every table coordinate in `keyQ` is in `base`   (BASE CONSTRUCTION: `base := liftSet D
                                                               keyQ`, as `runReach_of_image`).

Nothing about the visit, the table size or any numeral is used. `LostSpec.pure_false` shows the toy
case (`keyQ = ∅`). `LostSpec.mono` lets the analysis use any superset of the footprint, and
`LostSpec.of_base` discharges `held` when `base` is defined from `keyQ`. -/

namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

section
variable {Out : Type} (s : MachineState) (D : Finset Query)

/-- The minimal hypotheses on the key event for `Gate.sep` and `Gate.inBase`. -/
structure LostSpec (lost : OracleComp HashSpec Bool) (base : Set D) where
  /-- the coordinates the key event may read -/
  keyQ : Set Query
  /-- (image/key analysis) the key event reads only inside `keyQ` -/
  foot_sub : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∈ keyQ
  /-- (image/key analysis) none of them is a message-family query of the start state -/
  apart : ∀ q ∈ keyQ, q ∉ Set.range (message s)
  /-- (base construction) the table coordinates of `keyQ` are held fixed from the start -/
  held : ∀ q ∈ keyQ, ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ base

variable {s D}

/-- `Gate.sep` for a general key event. -/
theorem gate_sep {lost : OracleComp HashSpec Bool} {base : Set D} (L : LostSpec s D lost base) :
    ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message s) :=
  fun q hq => L.apart q (L.foot_sub q hq)

/-- `Gate.inBase` for a general key event. -/
theorem gate_inBase {lost : OracleComp HashSpec Bool} {base : Set D} (L : LostSpec s D lost base) :
    ∀ q ∈ footprint (liftM lost : OracleComp World Bool), ∀ hq : q ∈ D,
      (⟨q, hq⟩ : D) ∈ base :=
  fun q hq hqD => L.held q (L.foot_sub q hq) hqD

/-- The toy: `lost := pure false` needs nothing (`keyQ = ∅`). -/
def LostSpec.pure_false (base : Set D) : LostSpec s D (pure false : OracleComp HashSpec Bool) base where
  keyQ := ∅
  foot_sub := fun q hq => by
    simp only [liftM_pure, footprint_pure] at hq
    exact absurd hq (Finset.notMem_empty q)
  apart := fun q hq => absurd hq (Set.notMem_empty q)
  held := fun q hq => absurd hq (Set.notMem_empty q)

/-- A larger key set is as good, provided it is still apart from the messages and held. -/
def LostSpec.mono {lost : OracleComp HashSpec Bool} {base : Set D} (L : LostSpec s D lost base)
    (K : Set Query) (hK : L.keyQ ⊆ K) (apart : ∀ q ∈ K, q ∉ Set.range (message s))
    (held : ∀ q ∈ K, ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ base) : LostSpec s D lost base where
  keyQ := K
  foot_sub := fun q hq => hK (L.foot_sub q hq)
  apart := apart
  held := held

/-- `held` when `base` contains the lift of `keyQ` (as `liftSet D keyQ ⊆ base`, the shape in
`runReach_of_image`, where `base = {d | d.val ∈ baseQ}`). -/
def LostSpec.of_base {lost : OracleComp HashSpec Bool} {base : Set D} (K : Set Query)
    (foot_sub : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∈ K)
    (apart : ∀ q ∈ K, q ∉ Set.range (message s))
    (hb : ∀ d : D, d.val ∈ K → d ∈ base) : LostSpec s D lost base where
  keyQ := K
  foot_sub := foot_sub
  apart := apart
  held := fun q hq hqD => hb ⟨q, hqD⟩ hq

end

section
variable {Out : Type} {s : MachineState} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool} {base : Set D} {foot : Digest.Place → Stage → Set D}

/-- The `Gate` for a general key event from a `LostSpec` and the two visit-side fields. -/
def Gate.ofLost (L : LostSpec s D lost base)
    (family : ∀ h : Hash, evalWithAnswerFn h lost = false →
      Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (fresh : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
        ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
          retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
            v.fails w) :
    Gate s mark visit lost base foot where
  sep := gate_sep L
  inBase := gate_inBase L
  family := family
  fresh_visit := fresh

end

#print axioms gate_sep
#print axioms gate_inBase
#print axioms LostSpec.pure_false
#print axioms Gate.ofLost
end
end Uniform2752.GiveUp
