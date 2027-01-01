import SignLogRetainedBirth2752
import SignMenuCachedRoot

/-! See SignLogRetainedBirth2752.md. -/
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
open Verifier.PathBudget (width start repeats handoff leafIndex treeKind shallow)
open Verifier.Reference.Selected (Rows Table rowPair payloadAt Columns tipPacket Edges Joined)
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Uniform2752.CountScreen hiding row
open Stores.UpperOffer (Tree)
open Stores.UpperOffer.Callback (Completed Back)
variable {r : Retained x d w z s i}
open Alias29.U2752.HT3.Matched (Record)
variable {X : BitVec 128} {v : BitVec 256} {M B : ℕ}

def StoredTag (X : BitVec 128) (M B : ℕ) : Prop :=
  ∃ v : BitVec 256, X = PathMerge.parent v ∧ B = v.toNat % 2^120 % M

theorem recordTag (wr : Record s t v M) :
    StoredTag (packCell t (TopHash.slot s)) M
      (extractWord32 (t.getMem (TopHash.slot s + 24)) 0).toNat :=
  ⟨v,recordParent wr,wr.label⟩

theorem cachedTag {g : Stores.Cached.Args} (wr : Stores.Cached.Root g v t)
    (eq : B = v.toNat % 2^120 % M) :
    StoredTag (packCell t g.dest) M B := by
  refine ⟨v,?_,eq⟩
  rw [packCell,wr.first,wr.second]
  rfl

theorem StoredTag.value (e : StoredTag X M B) : X.toNat % 2^120 % M = B := by
  obtain ⟨v,rfl,rfl⟩ := e
  rw [PathMerge.parent_value,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  have same : ∀ n q : ℕ, (n % 2^120 + q * 2^120) % 2^120 = n % 2^120 := by
    intro n q
    omega
  rw [same]

def Compared (r : Retained x d w z s i) (g : Fin 5) : Prop :=
  ∀ m, m < width (profileIndex r.a) g → ∀ j : Fin 36,
    j.val = (Verifier.PathBudget.start (profileIndex r.a) g).val + m →
    let M := Wire.pathMod (profileIndex r.a) j
    M ≠ 1 → ∃ tag, StoredTag (r.nodes g m) M tag ∧
      StoredTag (BitVec.ofNat 128 (r.physical g m)) M tag

theorem Compared.matched {g : Fin 5} (c : Compared r g) :
    MatchedAt r g (r.nodes g) := by
  intro m hm j pos
  by_cases e : Wire.pathMod (profileIndex r.a) j = 1
  · simp [e]
  obtain ⟨tag,left,right⟩ := c m hm j pos e
  have small := r.o.small j
  rw [r.slotValue g hm pos] at small
  have eq := right.value
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show r.physical g m < 2^128 by omega)] at eq
  exact left.value.trans eq.symm

#print axioms StoredTag
#print axioms Compared

#print axioms recordTag
#print axioms cachedTag
#print axioms StoredTag.value
#print axioms Compared.matched
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
