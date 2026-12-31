import SignLogRetainedHead2752
import SignUpperTree
import VerifierLayerWire

/-! See SignLogRetainedDraw2752.md. -/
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
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.FieldTree.Sr (wireHWots TAG_H_WOTS)
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Stores.UpperOffer (Tree)

def callbackPair (s : MachineState) : Pair :=
  (s.getMem (s.getReg .x17 + 8) ++ s.getMem (s.getReg .x17),
   s.getMem (s.getReg .x18 + 8) ++ s.getMem (s.getReg .x18))

def callbackWords (s : MachineState) (l : Fin 4) : ℕ → Word
  | 0 => (Verifier.LayerDraw.leaf s l <<< (12 : ℕ)) ||| BitVec.ofNat 64 (4 + 256*l.val)
  | 1 => Verifier.LayerDraw.tree s l
  | 2 => s.getMem (s.getReg .x17)
  | 3 => s.getMem (s.getReg .x17 + 8)
  | 4 => s.getMem (s.getReg .x18)
  | 5 => s.getMem (s.getReg .x18 + 8)
  | _ => 0

structure CallbackAddress (s : MachineState) (A : Accepted) (l : Fin 4) : Prop where
  leaf : (Verifier.LayerDraw.leaf s l).toNat = Verifier.DrawEntry.leaf A l
  tree : Verifier.LayerDraw.tree s l = Verifier.DrawEntry.tree A l

theorem drawLeafSmall (A : Accepted) : ∀ l : Fin 4, Verifier.DrawEntry.leaf A l < 4096 := by
  let v := (layout A).1.1
  have a0 := v.1.isLt
  have a1 := v.2.1.isLt
  have a2 := v.2.2.1.isLt
  have a3 := v.2.2.2.isLt
  apply HeadTrail.four
  · change v.1.val < 4096
    omega
  · change v.2.1.val < 4096
    omega
  · change v.2.2.1.val < 4096
    omega
  · change v.2.2.2.val < 4096
    omega

theorem clearHigh (v : BitVec 128) : Alias29.Images.FieldTree.nodeHiBit (v.setWidth 129) = 0 := by
  rw [Alias29.Images.FieldTree.nodeHiBit,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_of_ge v 128 (by decide)]
  rfl

theorem callbackTag {l : Fin 4} {A : Accepted} (ad : CallbackAddress s A l) :
    callbackWords s l 0 = BitVec.ofNat 64 (4 + l.val * 2^8 + Verifier.DrawEntry.leaf A l * 2^12) := by
  have small := drawLeafSmall A l
  have tag : 4 + 256*l.val < 2^12 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [callbackWords,BitVec.toNat_or,BitVec.toNat_shiftLeft,ad.leaf,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show Verifier.DrawEntry.leaf A l <<< 12 < 2^64 by
      rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show 4 + 256*l.val < 2^64 by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt tag,Nat.shiftLeft_eq]
  omega

theorem CallbackAddress.packet {l : Fin 4} {A : Accepted} (ad : CallbackAddress s A l) :
    mkQuery 1 le_rfl (callbackWords s l) = Verifier.DrawEntry.request A l (callbackPair s) := by
  unfold Verifier.DrawEntry.request wireHWots
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 =>
    simp [callbackTag ad,TAG_H_WOTS,clearHigh,Nat.mod_eq_of_lt (drawLeafSmall A l),
      Nat.mod_eq_of_lt (show l.val < 16 by omega)]
  | 1 => simp [callbackWords,ad.tree]
  | 2 | 3 | 4 | 5 =>
    simp (disch := decide) [callbackWords,callbackPair,Alias29.Images.FieldTree.nodeLo0,
      Alias29.Images.FieldTree.nodeLo1,BitVec.extractLsb'_setWidth_of_le,
      BitVec.extractLsb'_append_eq_of_add_le,BitVec.extractLsb'_append_eq_of_le]
  | _+6 => rfl

theorem CallbackAddress.owner {A : Accepted} (ad : CallbackAddress s A 0) :
    query s = Verifier.DrawEntry.request A 0 (callbackPair s) := by
  rw [← ad.packet]
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

def upperIndex (h : Tree) : Fin 4 := ⟨h.idx,h.lt⟩

theorem CallbackAddress.upper {A : Accepted} {h : Tree} (ad : CallbackAddress s A (upperIndex h)) :
    Stores.UpperOffer.query h s = Verifier.DrawEntry.request A (upperIndex h) (callbackPair s) := by
  rw [← ad.packet]
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => cases h <;> rfl

#print axioms callbackPair
#print axioms callbackWords
#print axioms upperIndex

#print axioms drawLeafSmall
#print axioms clearHigh
#print axioms callbackTag
#print axioms CallbackAddress.packet
#print axioms CallbackAddress.owner
#print axioms CallbackAddress.upper
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
