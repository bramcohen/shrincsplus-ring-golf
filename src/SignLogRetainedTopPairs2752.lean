import SignLogRetainedTopTags2752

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

theorem SlotEq.labelAt (eq : SlotEq s t x) :
    TopSeek.label t x = TopSeek.label s x := by
  change (extractWord32 (t.getMem (x+24)) 0).zeroExtend 64 =
    (extractWord32 (s.getMem (x+24)) 0).zeroExtend 64
  rw [eq.tag]

theorem tagLabel (t : MachineState) (j : Nat) :
    savedTag t j = (TopSeek.label t (source t j)).toNat := by
  change _ = ((extractWord32 (t.getMem (source t j+24)) 0).zeroExtend 64).toNat
  exact (toNat_zext32 _).symm

theorem sourceStep (t : MachineState) (lo : 2 ≤ j) (lt : k < 2) :
    source t (2*j+k) = ptr (t.getMem (source t j+16)) k := by
  conv_lhs =>
    rw [source,if_neg (by omega),show (2*j+k)/2 = j by omega,show (2*j+k)%2 = k by omega]

theorem pairLinks (lo : 2 ≤ j) (slot : TopHash.slot v = source t j)
    (left : (v.getReg .x17).toNat < 2^32) (right : (v.getReg .x18).toNat < 2^32)
    (record : HT3.Matched.Record v t ans m) :
    source t (2*j) = v.getReg .x17 ∧ source t (2*j+1) = v.getReg .x18 := by
  have l := sourceStep t lo (by decide : 0 < 2)
  have e := sourceStep t lo (by decide : 1 < 2)
  rw [Nat.add_zero,ptr,← slot,record.left,ptr_truncate left] at l
  rw [ptr,← slot,record.right,ptr_truncate right] at e
  exact ⟨l,e⟩

theorem WalkCopy.pairAt (walk : WalkCopy hash r t D)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r) (boot : TopStart hash seed r)
    (lo : 2 ≤ j) (hi : j < 412) :
    PairWriteAt hash (savedHeader j) 0 (savedValue D (2*j),savedValue D (2*j+1))
      (savedValue D j) ∧ savedTag t (2*j) = savedTag t (2*j+1) := by
  cases walk.origin a lo (by omega) with
  | initial row place eq => omega
  | tip tip => omega
  | @pair v m inner copy ptrV slot fit md paired left right record children =>
    obtain ⟨l,e⟩ := pairLinks lo slot left right record
    have lc := children 0 (by decide)
    have rc := children 1 (by decide)
    rw [← sourceStep t lo (by decide : 0 < 2),Nat.add_zero,l] at lc
    rw [← sourceStep t lo (by decide : 1 < 2),e] at rc
    have here := copy.requestFields a (by omega : 1 ≤ j) (by omega)
    refine ⟨⟨v,t,m,here.headerAt ptrV,copy.treeZero boot,?_,record,?_⟩,?_⟩
    · rw [savedValue,savedValue,savedCell walk.saved (2*j) (by omega) (by omega),
        savedCell walk.saved (2*j+1) (by omega) (by omega),l,e,lc.packed,rc.packed]
      rfl
    · rw [savedValue,savedCell walk.saved j lo (by omega),slot]
    · rw [tagLabel,tagLabel,l,e,lc.labelAt,rc.labelAt]
      exact congrArg BitVec.toNat paired

theorem WalkCopy.pairTags (walk : WalkCopy hash r t D)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r) (boot : TopStart hash seed r)
    (lo : 1 ≤ j) (hi : j < 412) :
    savedTag t (2*j) = savedTag t (2*j+1) := by
  by_cases root : j = 1
  · subst j
    have l : source t 2 = t.getReg .x17 := by rw [source]; rfl
    have e : source t 3 = t.getReg .x18 := by rw [source]; rfl
    change savedTag t 2 = savedTag t 3
    rw [tagLabel,tagLabel,l,e]
    exact congrArg BitVec.toNat walk.paired
  exact (walk.pairAt a boot (by omega) hi).2

#print axioms SlotEq.labelAt
#print axioms tagLabel
#print axioms sourceStep
#print axioms pairLinks
#print axioms WalkCopy.pairAt
#print axioms WalkCopy.pairTags
end Alias29.U2752.SignerLog.HT3Walk
end
