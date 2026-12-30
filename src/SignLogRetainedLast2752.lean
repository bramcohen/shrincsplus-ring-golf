import SignLogRetainedOrder2752

/-! See SignLogRetainedLast2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff)
open PathWire (slot topCount ownerStart owner ownerNode lowerNode topNode)
variable {j : Fin 36} {m : ℕ}

theorem topNodeIndex (r : ℕ) (hr : r < 412) :
    HT3.node r (HT3.top r) = if r < 256 then 2 else 3 := by
  unfold HT3.node HT3.leaf HT3.top
  by_cases h : r < 312 <;> simp only [h,if_true,if_false] <;> split <;> omega

theorem pack_child (lo hi : Word) :
    (Signer.TopTokens.child lo hi).setWidth 128 = hi ++ lo := by
  unfold Signer.TopTokens.child
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth_of_le (by decide),
    Nat.mod_eq_of_lt (hi ++ lo).isLt]

theorem savedCell {tree : MachineState} (saved : SavedPath.Data tree d)
    (k : ℕ) (lo : 2 ≤ k) (hi : k < 824) :
    packCell d (HT3.ptr k) = packCell tree (SaveTop.source tree k) := by
  have a := saved.saved k lo hi
  change d.getMem (SaveTop.slot k + 8) ++ d.getMem (SaveTop.slot k) = _
  rw [a.low,a.high,MachineState.getMem_setPC,MachineState.getMem_setPC]
  rfl

theorem Retained.last (r : Retained x d w z s i) (launch : Launch x d w) :
    r.nodes 4 (repeats (profileIndex r.a) 4) = x.along.setWidth 128 := by
  have saved := launch.hit.saved x.scan.carry.path
  have count : ∀ k : Fin 4, repeats k 4 = topCount k := by decide +kernel
  have pos : 1 ≤ HT3.top x.p.2.2.2.val := by unfold HT3.top; split <;> decide
  have top : repeats (profileIndex r.a) 4 + 1 = HT3.top x.p.2.2.2.val := by
    rw [r.idx,count,← PathWire.top_count,Nat.sub_add_cancel pos]
  change packCell d (HT3.ptr (HT3.node x.p.2.2.2.val (repeats (profileIndex r.a) 4 + 1))) = _
  rw [top,topNodeIndex _ x.p.2.2.2.isLt,Paid.along,← x.returned.pair]
  split
  · have src : SaveTop.source x.tree 2 = x.tree.getReg .x17 := by rw [SaveTop.source]; rfl
    rw [savedCell saved 2 (by decide) (by decide),src]
    exact (pack_child _ _).symm
  · have src : SaveTop.source x.tree 3 = x.tree.getReg .x18 := by rw [SaveTop.source]; rfl
    rw [savedCell saved 3 (by decide) (by decide),src]
    exact (pack_child _ _).symm

#print axioms topNodeIndex
#print axioms pack_child
#print axioms savedCell
#print axioms Retained.last
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
