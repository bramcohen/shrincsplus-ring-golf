import SignLogRetainedTopInput2752

/-! See SignLogRetainedTopTip2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

open Alias29.U2752.LogHeap.Logical.Traverse (stepDirection)
open Alias29.U2752.LogCap.BootProof (FirstSeek)
open Attached.Route.HeadTrail (labels)

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.HT3Walk (SlotEq StaticCopy frame TopOrigin savedTipValue)
open Signer.SaveTop (source)
open Verifier.Reference.Selected (tipPacket)
open Verifier.Leaf (Packet)
open Attached.Route.HeadTrail (nonces)
variable {f k : Nat} {q : Word} {v u : MachineState} {P : Packet}

theorem openingWords (below : Alias29.U2752.HT3.FirstEntry.BelowHeap v u)
    (par : Alias29.U2752.HT3.FirstEntry.Parent u a) (tree : v.getMem 0xb2008 = 0) :
    Alias29.U2752.HT3.FirstEntry.words v = topWords a 0 0 := by
  have word (k : Nat) (hk : k < 9) :
      v.getMem (LeafMark.triples 0 + BitVec.ofNat 64 (8*k)) = topPart a 0 k := by
    have nat := SignerLog.HT3Walk.tripleAddress (by decide : 0 < 412) hk
    unfold topPart
    symm
    apply Eq.trans _ (below _ (.inr (by omega)))
    apply par.keep
    · intro bad
      rw [bad] at nat
      change 0x9a000 = _ at nat
      omega
    · intro bad
      rw [bad] at nat
      change 0x96018 = _ at nat
      omega
  funext n
  match n with
  | 0 =>
    have x2 : v.getMem 0x80010 = topPart a 0 2 := word 2 (by decide)
    have x5 : v.getMem 0x80028 = topPart a 0 5 := word 5 (by decide)
    have x8 : v.getMem 0x80040 = topPart a 0 8 := word 8 (by decide)
    rw [Alias29.U2752.HT3.FirstEntry.words,x2,x5,x8]
    rfl
  | 1 => exact tree
  | 2 => exact word 0 (by decide)
  | 3 => exact word 1 (by decide)
  | 4 => exact word 3 (by decide)
  | 5 => exact word 4 (by decide)
  | 6 => exact word 6 (by decide)
  | 7 => exact word 7 (by decide)
  | _+8 => rfl

theorem TopRun.opening (run : TopRun x d a t) :
    packCell a 0x4bbb50 = PathMerge.parent (x.h (TopHash.packet (topWords a 0 0))) := by
  obtain ⟨v,u,record,par,below,tree⟩ := run.boot.opening
  have val := record.value
  rw [openingWords below par tree] at val
  apply BitVec.eq_of_toNat_eq
  rw [packCell,par.keep _ (by decide) (by decide),par.keep _ (by decide) (by decide),
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (u.getMem 0x4bbb50).isLt,
    Nat.shiftLeft_eq,PathMerge.parent_value,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
    Nat.add_comm,Nat.mul_comm]
  exact val

theorem TopRun.nonceWord (run : TopRun x d a t) (bound : f < 412) :
    HT3.nonceValue d f =
      (extractWord32 (t.getMem (source t (HT3.leaf f)+16)) 0).zeroExtend 64 := by
  obtain ⟨lo,hi⟩ := HT3.leaf_bounds bound
  have e := (run.walk.saved.saved (HT3.leaf f) (by omega) hi).leaf lo
  rw [MachineState.getMem_setPC] at e
  change (extractWord32 (d.getMem (Signer.SaveTop.slot (HT3.leaf f)+16)) 0).zeroExtend 64 = _
  rw [e]

#print axioms openingWords
#print axioms TopRun.opening
#print axioms TopRun.nonceWord
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
