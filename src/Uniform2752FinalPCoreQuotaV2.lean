import Alias29ContactsTarget
import Alias29Owners
import Uniform2752FinalPCstDefs
import Uniform2752FinalPFeeShare
import Uniform2752FinalPHfeeExpand

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart in the old work): the two-stage prefix budget of the version-2
cell page, from the A43 note section 2.1: `sigma0`, `chiQuota`, `Prefix4`, `prefixCursor4`,
`depth4Count`, `tau4`, `omega4`, `prodSiteShare`, `suffixEntries`, `stageFactor`, `rootHits`,
`siteRawScore`, `CProd`, `rootFiber`, `nuWtProd`, `ZProd`. Definitions only; no hypotheses.
Change from the note: in `prefixCursor4` the bound `s₀.val < 2049` is
`lt_of_lt_of_le s₀.isLt ((Event.limits k).2.trans (by norm_num))` (the note used
`width <= 64` where `< 2049` is needed). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical BigOperators
noncomputable section

/-- [NEW] Stage-1 depth-`4` subtree factor `σ₀(0) = 0`, `σ₀(1) = 1/16`, `σ₀(i) = 2/i` (`i ≥ 2`). -/
def sigma0 (i : ℕ) : ℚ :=
  if i = 0 then 0 else if i = 1 then 1 / 16 else 2 / (i : ℚ)

/-- [NEW] Stage-2 depth-`4` collision redistribution multiplier `16 q / (q + 30 τ)`. -/
def chiQuota (q τ : ℕ) : ℚ :=
  (16 * (q : ℚ)) / ((q : ℚ) + 30 * (τ : ℚ))

/-- [NEW] Finite carrier of depth-`4` core prefixes `(s₀, b₄)`. -/
abbrev Prefix4 (k : Fin 3) : Type := Fin (Event.width k) × Bits 4

/-- [NEW] Depth-`4` cursor reached from root site `s₀` along `b₄ : Bits 4`. -/
def prefixCursor4 (k : Fin 3) (s₀ : Fin (Event.width k)) (b₄ : Bits 4) : Cursor :=
  let v : Word44 := (⟨s₀.val, (lt_of_lt_of_le s₀.isLt ((Event.limits k).2.trans (by norm_num)))⟩,
    fun i => if h : i.val < 4 then b₄ ⟨i.val, h⟩ else false)
  (fromRoute v).cursor 4

/-- [NEW] Number of helpers in `a : Fin q → Core k` passing through `(s₀, b₄)` at depth `4`. -/
def depth4Count (k : Fin 3) {q : ℕ} (a : Fin q → Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Bits 4) : ℕ :=
  (paths (routeOf k ∘ a)).count (prefixCursor4 k s₀ b₄)

/-- [NEW] Number of depth-`4` prefixes `(s₀, b₄)` occupied by `≥ 2` helpers of `a`. -/
def tau4 (k : Fin 3) {q : ℕ} (a : Fin q → Core k) : ℕ :=
  ((univ : Finset (Prefix4 k)).filter fun p => 2 ≤ depth4Count k a p.1 p.2).card

/-- [NEW] Unnormalized depth-`4` branch weight `c * σ₀(c)` (`0` at `0`, `1/16` at `1`, `2` at `≥ 2`). -/
def omega4 (k : Fin 3) {q : ℕ} (a : Fin q → Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Bits 4) : ℚ :=
  let c := depth4Count k a s₀ b₄
  (c : ℚ) * sigma0 c

/-- [NEW] Two-stage root-site threshold share `q^prod_a(s₀) ∈ [0, 1]`, summing over `s₀` to `≤ 1`. -/
def prodSiteShare (k : Fin 3) {q : ℕ} (a : Fin q → Core k)
    (s₀ : Fin (Event.width k)) : ℚ :=
  (16 / ((q : ℚ) + 30 * (tau4 k a : ℚ))) * ∑ b₄ : Bits 4, omega4 k a s₀ b₄

/-- [NEW] True suffix entry count from block `j` to `10` (summing `Alias29.added` directly,
matching `Contacts.blockLabels` at `src/Alias29Contacts.lean:175`). -/
def suffixEntries (k : Fin 3) {q : ℕ} (a : Fin q → Core k) (v : Word44) (j : ℕ) : ℕ :=
  ∑ b ∈ Finset.Ico j 11, ∑ d ∈ Finset.range 4,
    Short2755.Primary.RootGame.Alias29.added
      (paths (routeOf k ∘ a)).count
      Short2755.Primary.RootGame.Alias29.advance
      ((fromRoute v).cursor (4 * b + d))

/-- [NEW] Block-`j` prefix stage multiplier (`σ₀(k₁) * χ` at `j = 0`, `χ` on `1..3`, `1` on `4..11`). -/
def stageFactor (k : Fin 3) {q : ℕ} (a : Fin q → Core k) (v : Word44) (j : ℕ) : ℚ :=
  let p := routeOf k ∘ a
  if j = 0 then
    sigma0 ((paths p).count ((fromRoute v).cursor 4)) * chiQuota q (tau4 k a)
  else if j ≤ 3 then
    chiQuota q (tau4 k a)
  else 1

/-- [NEW] Root helper count at `s₀` for a ticket bucket `a : Bucket q` (`Alias29Batch.lean:7`). -/
def rootHits (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℕ :=
  (univ.filter fun h : Fin q => ((drawAll k (Fin q) a).1 h).1 = s₀).card

/-- [NEW] Root-site ordinary score contribution of `s₀` to `Load.unitCap k * ordinaryMass k a`
(`ordAmount_core` at `src/Uniform2752FinalPHfeeExpand.lean:42`, `atCore` at `src/Alias29ContactsTarget.lean:11`). -/
def siteRawScore (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℚ :=
  (Load.unitCap k / (Fintype.card (Core k) : ℚ)) *

    ∑ z ∈ univ.filter (fun z : Core k => z.1 = s₀), atCore k a z

/-- [NEW] Concrete root-fiber carrier `Option (Fin u × Bucket q)` for Product cell `(k, q)`.
Because `Bucket q ≃ (Fin q → Core k) × Strip (Fin q) × (Fin q → Event.Other k) × (Fin q → Column)`
via `drawAll k (Fin q)` (`src/Alias29ContactsActual.lean:17`), `Bucket q` already carries `(y, c)`,
so no outer Jensen step is needed between `hfeeAt` (`rd_ordFeeAt`, `src/Uniform2752FinalPHfeeExpand.lean:48`)
and `rootCost`. -/
abbrev CProd (k : Fin 3) (q : ℕ) : Type :=
  Option (Fin (Event.width k) × Batch.Bucket q)

/-- [NEW] Root-count fiber `{(s₀, a) | rootHits k s₀ a = k'}` (`k' = j₀ + 1`). -/
def rootFiber (k : Fin 3) (q k' : ℕ) : Finset (Fin (Event.width k) × Batch.Bucket q) :=
  univ.filter fun p => rootHits k p.1 p.2 = k'

/-- [NEW] Conditional root-share law weights on `CProd k q` for root multiplicity `k' = j₀ + 1`. -/
def nuWtProd (k : Fin 3) (q k' : ℕ) : CProd k q → ℚ
  | none =>
      let F := rootFiber k q k'
      if F.card = 0 then 1
      else 1 - (∑ p ∈ F, prodSiteShare k (drawAll k (Fin q) p.2).1 p.1) / (F.card : ℚ)
  | some p =>
      let F := rootFiber k q k'
      if p ∈ F ∧ F.card ≠ 0 then
        prodSiteShare k (drawAll k (Fin q) p.2).1 p.1 / (F.card : ℚ)
      else 0

/-- [NEW] Importance-scaled ordinary score `Z` on `CProd k q` (`X / q^prod` when `q^prod ≠ 0`). -/
def ZProd (k : Fin 3) (q : ℕ) : CProd k q → ℚ
  | none => 0
  | some p =>
      let sh := prodSiteShare k (drawAll k (Fin q) p.2).1 p.1
      if sh = 0 then 0 else siteRawScore k p.1 p.2 / sh
end
end Short2755.Primary.RootGame.Alias29.Reentry
