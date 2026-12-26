import Alias29ContactsFirstAll
import Uniform2752FinalPDiagLemmas

/-! Statement and proofs; built by the lead before landing.

Statement first. Per-cell `cellDiag` from the first-moment table (the aligned cells use it at the index-zero plan):
* `ordDiag_le_half (p : Block) : Draw2754P.ordDiag p <= (sum w, p.pre.x w * p.pre.m w) / 2`
  (from `Draw2754P.DiagLemmas.diagAt_le_half`, `p.pre.pos`, `p.pre.obs`, `p.pre.first`);
* `cellDiag_first {P : Plan} (h : Certified P) (k : Fin 3) (i : Fin 28) :
  (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) <= quoteFirst P k i / 2`
  (proof as `firstCellRate`: `cellMean`, then `firstAggregate` for the average of `lineAt`).
So with `quoteDiag k i := quoteFirst P k i / 2 = Load.unitCap k * (firstNumerator (Event.width k) (i+1) (P k i 0) / (Event.width k)^(i+1)) / 2`
the hypothesis `cellDiag` holds at every cell of every certified plan `P`; for the 44 aligned cells `P` is the plan whose index-zero
numerators are the `Mean.pack` values (`D(i+1, width k)` is then `firstNumerator .. / width^(i+1)`; that identification, through
`ChainDetailed.Mean.aligned` and `ChainDetailed.sumEq`, is NOT in this module).

Adapted from Uniform2754 `firstCellRate` (Alias29ContactsFirstAll) and `linearExact`/`physicalLinear` (Alias29ContactsGridLinear 9-25);
changes: the cell quantity is `ordDiag` instead of `linearFee`, bounded by half the first-moment line `sum x m` through `diagAt_le_half`
(the repair term is dropped: `ordDiag` is evaluated at extra = 0). New lemma `ordDiag_le_half` has no counterpart.
Joint satisfiability: `Certified P` is satisfiable for the candidate's plan (status (b)); no other hypothesis.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

theorem ordDiag_le_half (p : Block) :
    Draw2754P.ordDiag p ≤ (∑ w, p.pre.x w * p.pre.m w)/2 := by
  have amt : ∀ i, p.pre.amount (fun _ => 0) i = ∑ w, p.pre.x w * p.pre.g w i := by
    intro i
    simp [Prefix.amount]
  have nn : ∀ i, 0 ≤ ∑ w, p.pre.x w * p.pre.g w i :=
    fun i => sum_nonneg fun w _ => mul_nonneg (p.pre.pos w) (p.pre.obs w i)
  unfold Draw2754P.ordDiag
  refine (RootGame.mono p.μ (g := fun i => (1/2) * ∑ w, p.pre.x w * p.pre.g w i) (fun i => ?_)).trans ?_
  · rw [amt]
    exact le_trans (Draw2754P.DiagLemmas.diagAt_le_half (by decide +kernel) (nn i)) (by linarith)
  rw [RootGame.mul, interchange p.μ (fun w c => p.pre.x w * p.pre.g w c)]
  have e : ∀ w, p.μ.ev (fun c => p.pre.x w * p.pre.g w c) ≤ p.pre.x w * p.pre.m w := by
    intro w
    rw [RootGame.mul]
    exact mul_le_mul_of_nonneg_left (p.pre.first w) (p.pre.pos w)
  have := sum_le_sum fun w (_ : w ∈ univ) => e w
  linarith

theorem cellDiag_first {P : Plan} (h : Certified P) (k : Fin 3) (i : Fin 28) :
    (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤
      quoteFirst P k i / 2 := by
  let n := i.val+1
  let : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  have a := firstAggregate k (show Fintype.card (Fin n) ≤ 28 by rw [Fintype.card_fin];exact i.isLt)
    (h.nz k i) (h.step k i) (by rw [Fintype.card_fin];exact h.last k i)
  rw [Fintype.card_fin] at a
  rw [cellMean k i (fun p => Draw2754P.ordDiag p)]
  have step : avg (fun b : Build k n => Draw2754P.ordDiag (physical k (Nat.succ_pos i.val) b)) ≤
      avg (fun b : Build k n => lineAt k b.1 b.2.1 / 2) :=
    avgMono fun b => ordDiag_le_half (physical k (Nat.succ_pos i.val) b)
  have half : avg (fun b : Build k n => lineAt k b.1 b.2.1 / 2) =
      avg (fun b : Build k n => lineAt k b.1 b.2.1) / 2 := by
    unfold avg
    rw [← sum_div]
    ring
  have line : avg (fun b : Build k n => lineAt k b.1 b.2.1) ≤ quoteFirst P k i := by
    have e : avg (fun b : Build k n => lineAt k b.1 b.2.1) =
        avg (fun a : (Fin n → Core k) => avg (lineAt k a)) := by
      simp_rw [avgProd,avgConst]
    rw [e]
    exact a
  linarith

#print axioms ordDiag_le_half
#print axioms cellDiag_first
end
end Short2755.Primary.RootGame.Alias29.Reentry
