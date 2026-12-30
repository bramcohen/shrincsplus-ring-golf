import SignLogRetainedOffer2752

/-! See SignLogRetainedOwnerRead2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (Drawn baseAt)
open Signer (OwnerMenu OwnerTip)
open OwnerMatched (request)
variable {p : Place} {oracle : Hash} {v a z : MachineState} {m n r : ℕ}
open Stores.Owner.LogRows (JoinHeaders rows)
open HT3.Matched (Table Record)
variable {ptr : Word}

def stamp (s : MachineState) (x : Word) := (TopSeek.label s x).toNat

theorem stampSlot (s : MachineState) (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    stamp s (w b) = read s (b+24) := by
  have align : (w b).toNat%8 = 0 := by rw [small (by omega)]; exact al
  rw [stamp,TopSeek.label,TopSeek.word_eq_getWord32 align,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide)]
  change (s.getWord32 (w b+w 24)).toNat = _
  unfold read w
  rw [BitVec.ofNat_add]

theorem RowCopy.packed (copy : RowCopy s t b) : packCell t (w b) = packCell s (w b) := by
  have add : w b+8 = w (b+8) := by
    change w b+w 8 = _
    unfold w
    rw [BitVec.ofNat_add]
  rw [packCell,packCell,add,copy.low,copy.high]

theorem RowCopy.stamped (copy : RowCopy s t b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    stamp t (w b) = stamp s (w b) :=
  (stampSlot t al hi).trans (copy.label.trans (stampSlot s al hi).symm)

theorem RowCopy.children (copy : RowCopy s t b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    Lower.children t (w b) = Lower.children s (w b) := by
  obtain ⟨l,r⟩ := halves s al hi 16 (.inl rfl)
  obtain ⟨x,y⟩ := halves t al hi 16 (.inl rfl)
  have lo := x.symm.trans ((copy.links 0 (by decide)).trans l)
  have high : t.getWord32 (w (b+20)) = s.getWord32 (w (b+20)) := by
    simpa only [show b+4*1+16 = b+20 by omega] using copy.links 1 (by decide)
  have top := y.symm.trans (high.trans r)
  change ((extractWord32 (t.getMem (w b+w 16)) 0).zeroExtend 64,
    (extractWord32 (t.getMem (w b+w 16)) 1).zeroExtend 64) = _
  rw [lo,top] <;> rfl

theorem At.addressBound (a : At A c j ptr) (lay : Layout h A c s)
    (lo : 1 ≤ j) (hi : j < 2*h.count) : 0x104000 ≤ ptr.toNat ∧ ptr.toNat+32 ≤ 0x800000 := by
  obtain ⟨i,lt,rfl⟩ := a
  obtain ⟨_,min,_,max⟩ := lay.span lo hi lt
  rw [small (by omega)]
  exact ⟨min,max⟩

theorem At.round (a : At A c j ptr) (lay : Layout h A c s)
    (lo : 1 ≤ j) (hi : j < 2*h.count) : (ptr.truncate 32).zeroExtend 64 = ptr := by
  have := a.addressBound lay lo hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem Retains.operand (e : Retains h A c d s t) (lay : Layout h A c s)
    (a : At A c j ptr) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    packCell t ptr = packCell s ptr ∧ stamp t ptr = stamp s ptr := by
  obtain ⟨i,lt,rfl⟩ := a
  obtain ⟨al,_,_,max⟩ := lay.span lo hi lt
  have copy := e.copy j lo hi i lt
  exact ⟨copy.packed,copy.stamped al max⟩

#print axioms stampSlot
#print axioms RowCopy.packed
#print axioms RowCopy.stamped
#print axioms RowCopy.children
#print axioms At.addressBound
#print axioms At.round
#print axioms Retains.operand
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
