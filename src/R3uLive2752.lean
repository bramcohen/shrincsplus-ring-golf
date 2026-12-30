import R3uBlock2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf Alias29.U2754.Images
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr digit upperDigits payload)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom index number model)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load)
open Alias29.U2752.OfferClass (packet word0_toNat)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open ShrincsGolfCandidate.S2795.Wire (query_word)
variable {D : Finset Query} (hb : Bank.book ⊆ D) (k : Fin 3) (p : Place)
open Uniform2752.GiveUp.LogRows.Orders (RootModel Label Upper)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Fits Tracked root_upper sideShape
  slot_bound side Ports)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (labelDec lhs rhs)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber Loaded PaidMiss model_no_miss)
open Uniform2752.CountScreen (newCT)

theorem sides_ready {Q : Type} (M : RootModel Q Label (index k))
    (l : Fits M.left (sideShape k)) (r : Fits M.right (sideShape k)) :
    M.T ≤ 2^20 ∧ Upper k M.rootOldShortSlot := by
  have bl : Tracked k 1 M.left ∧ M.left.outDec = labelDec := l.base
  have br : Tracked k 1 M.right ∧ M.right.outDec = labelDec := r.base
  have count := Nat.add_le_add (l.slots.trans (slot_bound k)) (r.slots.trans (slot_bound k))
  exact ⟨count.trans (by decide +kernel),root_upper (i := index k) k rfl M bl.1 br.1⟩

theorem model_ready {Q : Type} (e : Ports k ↪ Q) :
    (model k e).T ≤ 2^20 ∧ Upper k (model k e).rootOldShortSlot :=
  sides_ready k (model k e) ((side k false).build (lhs e)).fits ((side k true).build (rhs e)).fits

def machineLive (l : Layer) (I : Inputs) (loaded : Loaded l I p)
    (c : Fin (newCT (layerNumber l).succ.val))
    (zero : (Cell D (addr (index (layerNumber l)).val p) → Ans) → Prop)
    (record : ∀ v, zero v → ∃ h, fullBlock v h ∧ PaidMiss l p I h c.val) :
    LiveRow (layerNumber l) (decoder hb (addr (index (layerNumber l)).val p)).split c zero := by
  let e := paidEmbedding hb (layerNumber l) p I
  let ports := (number (layerNumber l)).trans e
  have ready := model_ready (layerNumber l) ports
  refine ⟨Label,model (layerNumber l) ports,ready.1,ready.2,?_⟩
  intro v bad z good clear win
  obtain ⟨h,all,miss⟩ := record v bad
  exact model_no_miss loaded e z (block_atoms hb (layerNumber l) p I all)
    c (block_replies hb (layerNumber l) p all) good clear win miss

#print axioms machineLive

#print axioms sides_ready
#print axioms model_ready
end Uniform2752.Reuse.Mask.LogRows
end
