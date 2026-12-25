import Uniform2752OwnerShortage
import Alias29ColumnFamilyShapes
import Alias29JointContract
import Alias29PortSignerScan
import Uniform2754CallsSearch

/-! Statement and proofs; built by the lead before landing.

Which tree the signer's layer-0 search runs, as theorems.

**What the proved search contract builds.** `MsUFSpec` (`Alias29JointContract`) is the contract of
`ms_search` for the few-time top with `2 ^ u` owners, `4 ≤ u ≤ 6` (`u = 4` is 16 owners). Its search
tree is `ftsShape u = shape 4 (2 ^ u) u 0 0` (`Alias29SrContext`), a `Tr` whose caps and bits come
from `Alias29.Cycles.profiles` / `bits` through `mCap`, `mBit`, `mBitTip`, `mTop`, `mNonce`.
* (1) `fts_is_tr`: `shp (ftsShape u) = Alias29.Shortage.tr u` for `u = 4, 5, 6`. This is the `i ≠ 3` part of
  `Alias29.Shortage.Keys.Family.treeFacts` (`model i = ftsShape i` for `i ≥ 3`); `shp : Tr → Shp` is
  `Alias29ColumnModelScan.shp`. So the tree the contract searches IS the tree `errF .. (tr u)` bounds.
  `spine_searched`: its left spine (bits, list length per join, then the leaf list) is
  `(6, 722181), (9, 6839), (9, 1965), (7, 1096)`, leaf `422`: caps `6839, 1965, 1096, 422`, bits `6, 9, 9, 7`.
* (2) `spine_priced`, `profile_priced`: the priced tree of `bill` (`Uniform2754.Calls.shape .w16 =
  Owner.shape4`, `Uniform2754.Shortage.profile 16`) has bits `7, 9, 9, 8` and caps `9667, 2319, 1183, 616, 25, 5`.
  `searched_ne_priced` and `tr_ne_priced`: the two differ (by `decide`), already at the root bits
  (`6` against `7`) and at the first child cap (`6839` against `9667`); they share only the root list length `722181`.
* (3) **Which family the image can feed.** On this evidence the signer image can feed
  `Uniform2752.OwnerShortage.owner_loss_scan` / `_wide` (the searched tree, shortage bound `errF .. (tr u)`
  discharged by `scan_failure`), not the `owner_loss_low` / `_clash` family, whose `hs : pr owner ≤ bill u` is
  about the priced tree, which the contract does not search. What `covers` still needs beyond the shape
  match is the event-level link, named `OwnerCovers` below: a failed layer-0 search (outcome `none`, `x10 = 0`
  in `MsUFSpec`) is covered by `¬ Fulln A (tr 4) o` or the collision event, for the sample `o` of the search
  and `A = ShrincsGolfCandidate.Match.scan merkleNodeOf rsd` (`Alias29PortSignerScan.scan`, "the signer's second
  phase obeys the rules of `full_fail`"). Closest existing theorems: `Alias29ColumnModelScan.E_eq`, `UV_eq`,
  `orcT` (the model's lists equal `vls` / `luv` of the Match functions on `shp t`), `Alias29ColumnModelScan.sameNode`,
  `Alias29Miss.failed` and `failed_le` (the event `¬ Fulln D (tr i) o.1 ∨ ..`), `Alias29Scan.scan_failure`. None
  states that the machine's `none` outcome implies `¬ Fulln`; that is `OwnerCovers`, not proved here.

**Joint satisfiability.** The tree facts are consequences of `treeFacts` and kernel evaluation of closed lists.
`OwnerCovers` is satisfiable (`short := fun _ => False`), so `owner_loss_of_covers` has a consistent
hypothesis set. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Uniform2752.OwnerTreeFacts
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alias29.SearchCost
open Uniform2753.CountScreen.Rates (loss)

/-- The left spine of a shape: bits and list length of each join, then the leaf list. -/
def spine : Shp → List (ℕ × ℕ)
  | .tip r => [(0, r)]
  | .join b n l _ => (b, n) :: spine l

/-- The tree of `MsUFSpec` is the tree of `errF`. -/
theorem fts_is_tr (u : ℕ) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    Alias29.Images.FieldTree.Sr.Signer.shp (Alias29.Images.FieldTree.Sr.ftsShape u) = tr u := by
  have h := (Alias29.Shortage.Keys.Family.treeFacts (i := u) (by omega) (by omega)).1
  have e : Alias29.Shortage.Keys.Family.model u = Alias29.Images.FieldTree.Sr.ftsShape u := by
    unfold Alias29.Shortage.Keys.Family.model
    rw [if_neg (by omega)]
  rw [e] at h
  exact h

theorem spine_searched :
    spine (tr 4) = [(6, 722181), (9, 6839), (9, 1965), (7, 1096), (0, 422)] := by
  decide +kernel

theorem spine_priced :
    (spine (Uniform2754.Calls.shape .w16)).take 4 = [(7, 722181), (9, 9667), (9, 2319), (8, 1183)] := by
  decide +kernel

theorem profile_priced :
    (Uniform2754.Shortage.profile 16).map Prod.snd = [9667, 2319, 1183, 616, 25, 5] := by
  decide +kernel

theorem searched_ne_priced :
    (spine (tr 4)).take 4 ≠ (spine (Uniform2754.Calls.shape .w16)).take 4 := by
  rw [spine_searched, spine_priced]
  decide

theorem tr_ne_priced : tr 4 ≠ Uniform2754.Calls.shape .w16 := fun h =>
  searched_ne_priced (by rw [h])

/-- The missing event-level link, as a statement: a layer-0 shortage is covered by the failure of the
scan of the searched tree, or by the collision event. -/
def OwnerCovers (A : Scan merkleNodeOf rsd) (short collision : Orc Node Ans (tr 4) → Prop) : Prop :=
  ∀ ω, short ω → ¬ Fulln A (tr 4) ω ∨ collision ω

/-- With `OwnerCovers` and the collision bound, the layer-0 loss follows (`owner_loss_scan`). -/
theorem owner_loss_of_covers (A : Scan merkleNodeOf rsd) (short collision : Orc Node Ans (tr 4) → Prop)
    (h : OwnerCovers A short collision) (hc : pr collision ≤ 1 / 2 ^ 80) :
    pr short ≤ (loss 0 : ℝ) :=
  Uniform2752.OwnerShortage.owner_loss_scan A short collision h hc

theorem ownerCovers_false (A : Scan merkleNodeOf rsd) (collision : Orc Node Ans (tr 4) → Prop) :
    OwnerCovers A (fun _ => False) collision := fun _ h => h.elim

#print axioms fts_is_tr
#print axioms spine_searched
#print axioms spine_priced
#print axioms profile_priced
#print axioms searched_ne_priced
#print axioms tr_ne_priced
#print axioms owner_loss_of_covers
end Uniform2752.OwnerTreeFacts
