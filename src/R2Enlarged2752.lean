import R2RootSlots2752

/-! See R2Enlarged2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod rowChildCap label120 deltaCap deltaFormula)
open Uniform2752.GiveUp.LogRows.Orders (Causal FreshAt coupleEquiv coupleEquiv_fresh)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open Uniform2752.GiveUp.LogRows.Orders (RootModel Upper Owner lowBits slotBucketOvf
  slot_bucket_le slot_repeatsCap RepeatsCap)
open ShrincsGolfCandidate.Match (pr pr_or pr_mono)
open Uniform2752.JoinTails (Fixed exponent any_short_le)
open Uniform2753.CountScreen.Rates (loss)
open Uniform2754.Shortage (profile)
variable {J V : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J} {i : Fin 4}

def flagged {Q : Type} (M : RootModel Q V i) (z : Q → Ans) :=
  ¬ (M.rootOf z).Good i ∨ M.ovfOf z

def repeatSlot {Q : Type} (M : RootModel Q V i) (w : Tape M.T) :=
  ∃ p ∈ M.allRepPairs, lowBits 119 (w p.2) = lowBits 119 (w p.1)

def tapeBad {Q : Type} (M : RootModel Q V i) (w : Tape M.T) :=
  M.rootOldShortSlot w ∨ repeatSlot M w ∨ slotBucketOvf i M.childSlots w

def fullCoupling (sp : DrawSplit J) (M : RootModel sp.N V i) :
    Coupling (J → Ans) (Tape M.T) (fun v => flagged M (sp.equiv v).1) (tapeBad M) where
  Pad := Tape M.T
  Rest := (sp.N → Ans) × CarryPath.Table (2^256)
  perm := readerPerm sp M.causal
  covers := by
    rintro ⟨v,pad⟩ bad
    let z := (sp.equiv v).1
    let w := (readerPerm sp M.causal (v,pad)).1
    have fresh := readerPerm_fresh (sp := sp) M.causal v pad
    change flagged M z at bad
    change tapeBad M w
    by_cases good : (M.rootOf z).Good i
    · exact .inr (.inr (M.ovf_transfer z w fresh ⟨good,bad.resolve_left (not_not.mpr good)⟩))
    · rcases M.old_transfer z w fresh good with short|dup
      · exact .inl short
      · exact .inr (.inl dup)

theorem flagged_bound (sp : DrawSplit J) (M : RootModel sp.N V i)
    (card : #M.allRepPairs ≤ 2^40) :
    pr (fun v => flagged M (sp.equiv v).1) ≤
      pr M.rootOldShortSlot + (1/2^79 + (deltaCap i.val : ℝ)) := by
  have rep : RepeatsCap 40 (repeatSlot M) :=
    slot_repeatsCap M.allRepPairs card M.allRepPairs_sep (fun _ h => h)
  have r : pr (repeatSlot M) ≤ 1/2^79 := rep.bound (by decide)
  refine (fullCoupling sp M).bound.trans ?_
  unfold tapeBad
  exact (pr_or _ _).trans (add_le_add le_rfl
    ((pr_or _ _).trans (add_le_add r (slot_bucket_le i M.childSlots))))

#print axioms fullCoupling
#print axioms flagged_bound
end Uniform2752.Reuse.Mask.LogRows
end
