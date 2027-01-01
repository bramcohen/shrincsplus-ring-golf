import R3uHeader2752
import SignLogUpperBandMixed2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route (Request)
open Signer.Scan.Attached.Route.LowerCall (parent Environment slots)
open Signer.Scan (allCounts)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (stop successPC missPC)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders (Index Label pack Root)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.SearchCost (lost)
open Alias29.Shortage (Ans)
open Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layer} {I : Inputs} {h : Hash} {p : Place}
  {o s v w u old decoded : MachineState} {n k m : ℕ}
  {c : Fin (newCT (parent l).idx)} {f : Index → Ans} {xs : List Index}

open Uniform2752.GiveUp.LogRows (addr digit upperDigits payload)
open SignerLog.Scan.TargetStages (rowIndex fits_credit)
open Alias29.U2752.OfferClass (packet)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index model number Atom)

/-- A completed zero, keeping the actual place and the actual installed states. -/
def PaidMiss (l : Layer) (p : Place) (I : Inputs) (h : Hash) (target : ℕ) : Prop :=
  ∃ (y : Place) (old decoded o s v w u : MachineState) (n k m : ℕ),
    addr (rowIndex l).val y = addr (rowIndex l).val p ∧
    Request LogCap.extra old decoded y n k l o ∧ allCounts (Signer.Scan.Bitmap.mem o) ∧
    (o.getMem 0x18f0).toNat = target ∧
    LowerFrames.Leaf l (resultPC l) o s ∧ SignerLog.Leaf.Built l h s v ∧
    Source l I v ∧ LogHeap.First l v w ∧
    Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w u m ∧ u.pc = missPC l

theorem catalog_no_miss {i : Fin 4} (ei : i = rowIndex l)
    (r : Root) (target : Fin (newCT i.val))
    (replies : ∀ j, h (packet i.val (digit p i) (upperDigits p i) (payload j)) = f j)
    (lists : ∃ M, Catalog l I h M ∧ r.order i <+: (line l M 1).allPairs.map pack)
    (win : lost (strictHit target) (matchOffer target) f (r.order i) 14 = false) :
    ¬ PaidMiss l p I h target.val := by
  subst i
  rintro ⟨y,old,decoded,o,s,v,w,u,n,k,m,same,req,tab,carry,lead,built,src,first,path,miss⟩
  obtain ⟨M,cat,order⟩ := lists
  obtain ⟨A,pred,start⟩ := cat.start (paid_read req same replies) order
  exact installed_no_miss (c := target) req tab lead built first src carry
    (fits_credit r l) pred start win path miss

theorem paid_index (l : Layer) : index (layerNumber l) = rowIndex l := by
  cases l <;> rfl

theorem model_no_miss {Q : Type} [DecidableEq Q]
    (loaded : Loaded l I p) (e : Atom ↪ Q) (z : Q → Ans)
    (read : ∀ x, z (e x) = h (x.query (load I) (layerNumber l) p))
    (target : Fin (newCT (index (layerNumber l)).val))
    (replies : ∀ j, h (packet (index (layerNumber l)).val (digit p (index (layerNumber l)))
      (upperDigits p (index (layerNumber l))) (payload j)) = f j) :
    let i := index (layerNumber l)
    let T := model (layerNumber l) ((number (layerNumber l)).trans e)
    (T.rootOf z).Good i → ¬ T.ovfOf z →
    lost (strictHit target) (matchOffer target) f ((T.rootOf z).order i) 14 = false →
    ¬ PaidMiss l p I h target.val := by
  intro i T good clear win
  have lists := model_lists (h := h) (z := z) loaded e read good clear
  exact catalog_no_miss (paid_index l) (T.rootOf z) target replies lists win

#print axioms catalog_no_miss
#print axioms paid_index
#print axioms model_no_miss
end Alias29.U2752.LogHeap.Logical.Upper
end
