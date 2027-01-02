import R3uWords2752
import SignLogRetryLower2752
import SignLogStoppedZero2752

/-! See R3uReturn2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752
open Alias29.U2752.Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Alias29.U2752.SignerLog.Scan (lowerRow)
open Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex missPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.LogHeap.Logical (Source source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber PaidMiss)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr upperDigits)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.CountScreen (newCT)
variable {l : Layer} {p y : Place} {h : Hash}
  {old decoded o s v w u : MachineState} {n k m : ℕ}

def storesTri (l : Layer) (v : MachineState) (t : Tri (layerNumber l).val) : Prop :=
  ∀ j : Fin (leaves (layerNumber l).val), ∀ a : Fin 3,
    threeWords (fun b => v.getMem (source j.val b)) a.val = (t j a).val

theorem tree_at_row (same : addr (rowIndex l).val y = addr (rowIndex l).val p) :
    upperDigits y (layerNumber l).castSucc = upperDigits p (layerNumber l).castSucc := by
  cases l with
  | ht0 =>
    have e : y.2 = p.2 := Addr.branch.inj same
    exact congrArg branchNumber e
  | ht1 =>
    have e : y.2.2 = p.2.2 := Addr.suffix.inj same
    exact congrArg tailNumber e
  | ht2 =>
    have e : y.2.2.2 = p.2.2.2 := Addr.top.inj same
    exact congrArg Fin.val e

theorem tagged_source {t : Tri (layerNumber l).val}
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p)
    (req : Request LogCap.extra old decoded y n k l o)
    (lead : LowerFrames.Leaf l (resultPC l) o s) (built : SignerLog.Leaf.Built l h s v)
    (tagged : storesTri l v t) :
    Source l (taggedInputs (layerNumber l) p t) v := by
  constructor
  · have eq := SignerLog.Scan.OfferWire.shifted
      (SignerLog.Scan.OfferWire.fields req.coords req.fields) (layerNumber l).castSucc
    rw [tree_at_row same] at eq
    refine (built.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans
      (lead.index.trans (req.treeIndex.trans ?_))
    cases l <;> exact eq
  · intro f hf b hb
    have len : LogHeap.Logical.leaves l = leaves (layerNumber l).val := by cases l <;> rfl
    let j : Fin (leaves (layerNumber l).val) := ⟨f,len ▸ hf⟩
    exact word_of_triple t j _ (tagged j) b hb

#print axioms tree_at_row
#print axioms tagged_source
end Uniform2752.Reuse.Mask.LogRows
end
