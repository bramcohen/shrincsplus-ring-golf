import SignLogRetainedTopStart2752
import SignLogRetainedTags2752

/-! See SignLogRetainedTopPairs2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

open HT3.Frames (addr leafNo)
open HT3.Launch.Layout (roundtrip modulus_ok)
variable {seed : BitVec 128} {ra sp : Word}

open SignerLog.Scan.TargetStages.Retry.A5 (packCell savedCell StoredTag PairWriteAt recordTag callbackPair)
open Signer.SaveTop (source ptr)
open HT3Clear (TopStart)
variable {D : MachineState} {ans : BitVec 256}

def savedValue (D : MachineState) (j : Nat) := packCell D (Signer.Scan.HT3.ptr j)

def savedTag (t : MachineState) (j : Nat) :=
  (extractWord32 (t.getMem (source t j + 24)) 0).toNat

def savedHeader (j : Nat) :=
  HT3.Frames.header j (HT3.Frames.origin j) (HT3.Frames.level j)

theorem SlotEq.packed (eq : SlotEq s t x) : packCell t x = packCell s x := by
  rw [packCell,eq.hi,eq.lo]
  rfl

theorem initialValue (a : HT3.Launch.Loaded .sign hash seed ra sp r) :
    ∃ ans : BitVec 256, packCell r 0x4bbb50 = PathMerge.parent ans ∧
      (extractWord32 (r.getMem 0x4bbb68) 0).toNat = 0 := by
  obtain ⟨v,x,y,z,_,_,_,rest⟩ := a.readback
  dsimp only at rest
  obtain ⟨val,tag,_⟩ := rest
  refine ⟨hash (TopHash.packet (HT3.Launch.payload x y z)),?_,tag⟩
  apply BitVec.eq_of_toNat_eq
  rw [packCell,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (r.getMem 0x4bbb50).isLt,
    Nat.shiftLeft_eq,PathMerge.parent_value,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rw [Nat.add_comm,Nat.mul_comm]
  exact val

theorem savedTipValue {l : Word} (wr : TopHash.Saved v u ans l 0 m)
    (eq : SlotEq u t (TopHash.slot v)) :
    packCell t (TopHash.slot v) = PathMerge.parent ans ∧
      (extractWord32 (t.getMem (TopHash.slot v+24)) 0).toNat = ans.toNat % 2^120 % m := by
  obtain ⟨s,_,pos,entry⟩ := wr
  rw [eq.packed,eq.tag,← pos]
  refine ⟨?_,entry.label⟩
  rw [packCell,entry.hi,entry.lo,TopHash.high,BitVec.or_comm]
  rfl

theorem TopOrigin.storedTag (o : TopOrigin hash r t j x)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r) (lo : 2 ≤ j) (hi : j < 824) :
    StoredTag (packCell t x) (HT3.Frames.modulus (j/2))
      (extractWord32 (t.getMem (x+24)) 0).toNat := by
  cases o with
  | initial row place eq =>
    subst j x
    obtain ⟨ans,val,tag⟩ := initialValue a
    rw [eq.packed,eq.tag,show HT3.Frames.modulus (512/2) = 1 by decide +kernel]
    refine ⟨ans,val,?_⟩
    rw [Nat.mod_one]
    exact tag
  | @tip v u m tip copy ptrV slot fit md wr eq =>
    subst x
    rw [← copy.modulusAt a lo hi ptrV fit md]
    exact ⟨_,savedTipValue wr eq⟩
  | pair inner copy ptrV slot fit md paired left right record children =>
    subst x
    rw [← copy.modulusAt a lo hi ptrV fit md]
    exact recordTag record

theorem WalkCopy.tagAt (walk : WalkCopy hash r t D)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r) (lo : 2 ≤ j) (hi : j < 824) :
    StoredTag (savedValue D j) (HT3.Frames.modulus (j/2)) (savedTag t j) := by
  rw [savedValue,savedCell walk.saved j lo hi]
  exact (walk.origin a lo hi).storedTag a lo hi

#print axioms SlotEq.packed
#print axioms initialValue
#print axioms savedTipValue
#print axioms TopOrigin.storedTag
#print axioms WalkCopy.tagAt
end Alias29.U2752.SignerLog.HT3Walk
end
