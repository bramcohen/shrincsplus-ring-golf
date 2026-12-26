import Alias29ContactsGrid
import Alias29ContactsTarget
import Uniform2752FinalPProductCellBoundsB

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the table-independent first half of `hfeeAt`,
stated on the actual cell `actualGrid.cell k i b = physical k (succ_pos i) (b (k,i))`
(Alias29ContactsGrid), nothing assumed.
* `ordAmount`: the ordinary part of the amount (`pre.amount 0`) of the physical
  block equals `unitCap k * ordinaryMass k (present k b c)`. It is
  `physicalAmount` minus the `additional` extra, via `allRegular`.
* `ordAmount_core`: the same as `unitCap k * avg (atCore k a)` over cores
  (`targetMean`; `tariffSum` and `coreInj` are inside `throughTarget`).
* `rd_ordFeeAt`: `rd k i (ordFeeAt θ)` is the flat average over buckets
  of the fee `Moment.fee θ (unitCap k * ordinaryMass k a)`
  (`cellMean`, `guardMean`, `integrated`).
Not in this file (waits for the table): the quota split. The sketch's
`allOwners.le` is not on main (`Population.allOwners` is the equality
`∑ x, count (0,x) = card H`), so the bound `∑ z, quota z ≤ 1` must be stated
before the split with `fee_split`.
The hypotheses are jointly satisfiable: they are only `k`, `i`, `θ`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxRecDepth 11000

theorem ordAmount (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n) (c : Fin n → Column) :
    (physical k hn b).pre.amount (fun _ => 0) c =
      Load.unitCap k * ordinaryMass k (present k b c) := by
  have h := physicalAmount k hn b c
  have e : (physical k hn b).pre.amount (physical k hn b).extra c =
      additional k (present k b c) + (physical k hn b).pre.amount (fun _ => 0) c := by
    simp only [Prefix.amount, zero_add]
    try rfl
  rw [e, allRegular] at h
  linarith

theorem ordAmount_core (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n) (c : Fin n → Column) :
    (physical k hn b).pre.amount (fun _ => 0) c =
      Load.unitCap k * avg (atCore k (present k b c)) := by
  rw [ordAmount]
  exact congrArg (fun z => Load.unitCap k * z) (targetMean k (present k b c))

theorem rd_ordFeeAt (k : Fin 3) (i : Fin 28) (θ : ℚ) :
    rd k i (ordFeeAt θ) =
      avg (fun a : Bucket (i.val + 1) => Moment.fee θ (Load.unitCap k * ordinaryMass k a)) := by
  unfold rd
  rw [cellMean k i (ordFeeAt θ)]
  have h : ∀ b : Build k (i.val + 1), ordFeeAt θ (physical k (Nat.succ_pos i.val) b) =
      avg (fun c => Moment.fee θ (Load.unitCap k * ordinaryMass k (present k b c))) := by
    intro b
    unfold ordFeeAt
    refine (guardMean (H := Fin (i.val + 1)) _).trans ?_
    apply congrArg avg
    funext c
    exact congrArg (Moment.fee θ) (ordAmount k _ b c)
  simp_rw [h]
  exact integrated k (fun a : Bucket (i.val + 1) => Moment.fee θ (Load.unitCap k * ordinaryMass k a))

#print axioms ordAmount
#print axioms ordAmount_core
#print axioms rd_ordFeeAt
end
end Short2755.Primary.RootGame.Alias29.Reentry
