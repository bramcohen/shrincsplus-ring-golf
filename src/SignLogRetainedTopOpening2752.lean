import SignLogRetainedTopCompare2752
import SignLogRetainedTips2752

noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

def topPart (a : MachineState) (f k : Nat) :=
  a.getMem (LeafMark.triples f + BitVec.ofNat 64 (8*k))

def topBase (f : Nat) := HT3.word (256 + 3*2^12 + f*2^16)

def topWords (a : MachineState) (f : Nat) (n : Word) : Nat → Word
  | 0 => topBase f ||| (n <<< (33:Nat)) ||| (topPart a f 2 <<< (40:Nat)) |||
      (topPart a f 5 <<< (41:Nat)) ||| (topPart a f 8 <<< (42:Nat))
  | 1 => 0
  | 2 => topPart a f 0
  | 3 => topPart a f 1
  | 4 => topPart a f 3
  | 5 => topPart a f 4
  | 6 => topPart a f 6
  | 7 => topPart a f 7
  | _ => 0

theorem topTipLayout : ∀ f : Fin 412,
    Alias29.U2752.HT3.Frames.leafNo (HT3.leaf f.val) = f.val ∧
      savedHeader (HT3.leaf f.val) = topBase f.val := by
  -- RetainedTopLeafCost2752.md
  intro f
  have bound := f.isLt
  have lo := (HT3.leaf_bounds bound).1
  have number : Alias29.U2752.HT3.Frames.leafNo (HT3.leaf f.val) = f.val := by
    unfold Alias29.U2752.HT3.Frames.leafNo HT3.leaf
    split_ifs <;> omega
  refine ⟨number,?_⟩
  have idx : Alias29.U2752.HT3.Frames.leaf (HT3.leaf f.val)
      (Alias29.U2752.HT3.Frames.origin (HT3.leaf f.val)) = BitVec.ofNat 64 f.val := by
    unfold Alias29.U2752.HT3.Frames.leaf Alias29.U2752.HT3.Frames.origin HT3.leaf
    by_cases deep : f.val < 312
    · have lg : Nat.log2 (f.val + 512) = 9 :=
        (Nat.log2_eq_iff (by omega)).2 ⟨by omega,by omega⟩
      rw [if_pos deep,if_neg (by omega),lg]
      apply BitVec.eq_of_toNat_eq
      simp only [Alias29.U2752.HT3.Frames.w,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · rw [if_neg deep,if_pos (by omega)]
      apply BitVec.eq_of_toNat_eq
      simp only [Alias29.U2752.HT3.Frames.w,BitVec.toNat_add,BitVec.toNat_ofNat,
        show (-100#64).toNat = 18446744073709551516 by decide]
      omega
  rw [savedHeader,Alias29.U2752.HT3.Frames.header,if_neg (Nat.not_lt.mpr lo),idx,BitVec.or_comm]
  exact bv_or_shift_eq_add (a := 256 + 3*2^12) (b := f.val) (k := 16)
    (by decide) (by decide) (by omega)

theorem topNonceShift (q : Word) :
    ((q.truncate 32).zeroExtend 64 <<< (33:Nat)) = q <<< (33:Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,SignerLog.HT3Walk.toNat_zext32,
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

theorem topTripleWords (copy : StaticCopy a v) (boot : TopStart x.h (x.sk.extractLsb' 128 128) a)
    (bound : f < 412) (hd : TopHash.header v = topBase f)
    (ptr : TopHash.triple v = LeafMark.triples f)
    (nonce : q = ((TopHash.nonce v).truncate 32).zeroExtend 64) :
    TopHash.tipWords v = topWords a f q := by
  have word (k : Nat) (hk : k < 9) :
      v.getMem (LeafMark.triples f + BitVec.ofNat 64 (8*k)) = topPart a f k :=
    copy.tripleWord bound hk
  funext n
  match n with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,topWords,hd,ptr,nonce,topNonceShift]
    have x2 : v.getMem (LeafMark.triples f + 16) = topPart a f 2 := word 2 (by decide)
    have x5 : v.getMem (LeafMark.triples f + 40) = topPart a f 5 := word 5 (by decide)
    have x8 : v.getMem (LeafMark.triples f + 64) = topPart a f 8 := word 8 (by decide)
    rw [x2,x5,x8]
  | 1 => exact copy.treeZero boot
  | 2 =>
    rw [TopHash.tipWords,ptr]
    have e := word 0 (by decide)
    change v.getMem (LeafMark.triples f + 0) = _ at e
    rw [BitVec.add_zero] at e
    exact e
  | 3 => rw [TopHash.tipWords,ptr]; exact word 1 (by decide)
  | 4 => rw [TopHash.tipWords,ptr]; exact word 3 (by decide)
  | 5 => rw [TopHash.tipWords,ptr]; exact word 4 (by decide)
  | 6 => rw [TopHash.tipWords,ptr]; exact word 6 (by decide)
  | 7 => rw [TopHash.tipWords,ptr]; exact word 7 (by decide)
  | _+8 => rfl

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

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
