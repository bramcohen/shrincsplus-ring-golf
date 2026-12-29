import Top2752ScanRootPick

/-!
# The retry field of the keygen tie

Status: proves the `first`, `picked` and `retry` fields of `KeygenTie.Tie` for the pass
predicate `retryPass T o w ∧ FirstIndices o`; not shown: the `leaves` field and the seek
predicate `retrySeek` it must reach.

Definitions. `retrySteps = downSteps 822 + rootSteps`, `retryBlocks = downBlocks 822`: the step
and block allowance of the retry pass. `tiePass T o w`: `retryPass T o w ∧ FirstIndices o`.

Statements.
* `first_tie`: from `retrySeek ls s`, `firstPass (triples ls)` runs within `rootBound` steps to
  `tiePass`, with the bounds of `first_retry_field`.
* `picked_tie`: `picked_field` for `tiePass`.
* `retry_run`: from `RetryAt T x w` and `FirstIndices (.retry x)`, `recover T x` runs within
  `retrySteps` steps to `TopCall.Terminal 0x1148 z (o.map (narrow ∘ scanFull.pair))` and
  `Saved z 0x1020`, with at most `retryBlocks` blocks and at most `130 * blocks + 4 * retrySteps`
  cycles.
* `retry_tie`: `retry_run` in the form of the `retry` field.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

private theorem bind_flat {im : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun im s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun im t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun im s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

def retrySteps : Nat := downSteps 822 + rootSteps

def retryBlocks : Nat := downBlocks 822

def tiePass (T : Leaves) (o : Outcome) (w : MachineState) : Prop :=
  retryPass T o w ∧ FirstIndices o

theorem first_tie (ls : List Leaf) (s : MachineState) (h : retrySeek ls s) :
    SimRun Keygen.Image2752.image s (firstPass (triples ls)) rootBound (fun t o c =>
      c.blocks ≤ rootBound ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        tiePass (triples ls) o t) :=
  ((first_retry_field ls s h).inv (firstPass_indices (triples ls))).conseq le_rfl
    fun _ _ _ ⟨⟨b, c, p⟩, i⟩ _ => ⟨b, c, p, i⟩

theorem picked_tie (T : Leaves) (a c : Tree) (w : MachineState)
    (h : tiePass T (.picked a c) w) :
    ∃ k cyc z, k ≤ 0 ∧ cyc ≤ 0 ∧ Steps Keygen.Image2752.image w k cyc z ∧
      TopCall.Terminal 0x1148 z (some (KeygenTie.narrow (a.val, c.val))) ∧
      TopCall.Saved z 0x1020 :=
  picked_field T a c w h.1

theorem retry_run {T : Leaves} {x : Half} {w : MachineState} (h : RetryAt T x w)
    (idx : FirstIndices (.retry x)) :
    SimRun Keygen.Image2752.image w (recover T x) retrySteps (fun z o c =>
      c.blocks ≤ retryBlocks ∧ c.cycles ≤ 130 * c.blocks + 4 * retrySteps ∧
      TopCall.Terminal 0x1148 z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved z 0x1020) := by
  show SimRun _ w (batchDown T 822 (retryHeap x) >>= fun H => pure (rootPick H)) _ _
  refine bind_flat (h.down idx) fun t H' c₁ hp s₁ => (root_pick hp.1).conseq le_rfl ?_
  rintro z o c₂ ⟨term, saved, zero, fair⟩ s₂
  have f := Fair.add hp.2.1 fair
  have b₁ := hp.2.2
  unfold Fair at f
  simp only [ExecCost.add] at f ⊢
  refine ⟨by unfold retryBlocks; omega, by unfold retrySteps; omega, term, saved⟩

theorem retry_tie (T : Leaves) (x : Half) (w : MachineState) (h : tiePass T (.retry x) w) :
    SimRun Keygen.Image2752.image w (recover T x) retrySteps (fun z o c =>
      c.blocks ≤ retryBlocks ∧ c.cycles ≤ 130 * c.blocks + 4 * retrySteps ∧
      TopCall.Terminal 0x1148 z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved z 0x1020) :=
  retry_run h.1 h.2

#print axioms first_tie
#print axioms picked_tie
#print axioms retry_run
#print axioms retry_tie

end Alias29.U2752.Top.Mem
