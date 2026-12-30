import R2Price2752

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
open Uniform2752.CountScreen (data newCT)
open Uniform2752.GiveUp.DirectRows (listSeries)
open Uniform2752.GiveUp.LogRows.Orders (oldWidth)

theorem unflagged_good (M : RootModel sp.N V i) (z : sp.N → Ans) (ok : ¬ flagged M z) :
    (M.rootOf z).Good i := by
  exact Classical.byContradiction (fun h => ok (Or.inl h))

def readerLists (sp : DrawSplit J) (M : RootModel sp.N V i) (c : Fin (newCT i.val))
    (h : pr (fun v => flagged M (sp.equiv v).1) ≤ (loss i.val : ℝ)) :
    Lists i.val sp where
  carry := c
  short := flagged M
  pairs z ok := listSeries _ ((M.rootOf z).size i (unflagged_good (sp := sp) M z ok))
    (((M.rootOf z).unique i (unflagged_good (sp := sp) M z ok)).sublist (List.take_sublist _ _))
  bound := h

theorem listSeries_order {A : Type} {n : ℕ} (L : List A) (count : L.length = n)
    (unique : L.Nodup) : List.ofFn (fun j => listSeries L count unique j) = L := by
  subst n
  exact List.ofFn_get L

theorem readerLists_order (sp : DrawSplit J) (M : RootModel sp.N V i) (c : Fin (newCT i.val))
    (h : pr (fun v => flagged M (sp.equiv v).1) ≤ (loss i.val : ℝ))
    (z : sp.N → Ans) (ok : ¬ flagged M z) :
    List.ofFn (fun j => (readerLists sp M c h).pairs z ok j) =
      ((M.rootOf z).draws (oldWidth i.val)).take (data i.val).offers := by
  have good := unflagged_good (sp := sp) M z ok
  exact (listSeries_order _ ((M.rootOf z).size i good)
    (((M.rootOf z).unique i good).sublist (List.take_sublist _ _))).trans
      ((M.rootOf z).priced i good)

def upperListsOfRoot (sp : DrawSplit J) {k : Fin 3} (M : RootModel sp.N V k.succ)
    (card : #M.allRepPairs ≤ 2^40) (old : Upper k M.rootOldShortSlot)
    (c : Fin (newCT k.succ.val)) : Lists k.succ.val sp :=
  readerLists sp M c (reader_upper sp M card old)

def ownerListsOfRoot (sp : DrawSplit J) (M : RootModel sp.N V 0)
    (card : #M.allRepPairs ≤ 2^40) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (old : Owner 722181 (profile u) M.rootOldShortSlot)
    (c : Fin (newCT 0)) : Lists 0 sp :=
  readerLists sp M c (reader_owner sp M card hu old)

#print axioms upperListsOfRoot
#print axioms ownerListsOfRoot

#print axioms unflagged_good
#print axioms listSeries_order
#print axioms readerLists_order
end Uniform2752.Reuse.Mask.LogRows
end
