import SignLogRingReadMeta2752
import SignLogRingReadLine2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag)
open RingRows.Twin (initial serial guard_serial)
open Stores.RingMeta (Ordinary item slot)
open Uniform2754.Calls (cap)

structure Params (A : Accepted) (z : MachineState) : Prop where
  head : z.getMem 4096 = Unpack.tag A
  pad : z.getMem 4112 = 0
  rows : ∀ j, j ≤ 45 → Forward.RowWord (z.getMem (RingRows.addr j)) (Forward.seed A)
    (Forward.route A) j (if j = 45 then (extractByte (z.getMem (RingRows.addr j)) 5).toNat else cap j)
    (Forward.value A j)
  last : (z.getByte 5166).toNat = Forward.value A 46

variable {x : Paid} {d w' z s i a b u v d₀ w₀ z₀ : MachineState} {y j : ℕ}

theorem params (r : Retained x d₀ w₀ z₀ s i) (f : Front x d w' y u z a b)
    (launch : Launch x d w') (start : Ordinary z v) : Params r.a v := by
  refine ⟨start.head.trans (r.rowTag f).symm,start.pad,?_,?_⟩
  · intro j hj
    change Forward.RowWord (v.getMem (slot j)) _ _ _ (if j = 45 then
      (extractByte (v.getMem (slot j)) 5).toNat else cap j) _
    rw [start.saved j (by omega)]
    have read := metaWord r f launch j (by omega)
    by_cases top : j = 45
    · rw [if_pos top,read.degree]
      exact read
    · have small : cap j < 2^8 := by unfold cap; split_ifs <;> decide
      rw [f.ring.parameters.caps j (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at read
      rw [if_neg top]
      exact read
  · change (extractByte (v.getMem 5160) 6).toNat = _
    rw [start.outside 5160 (by decide) (by decide) (.inl (by decide))]
    exact r.rowDigit f launch 46 (by decide)

theorem Params.move (p : Params A s) (f : Frame s v) : Params A v := by
  refine ⟨(f 4096 (by decide)).trans p.head,(f 4112 (by decide)).trans p.pad,?_,?_⟩
  · intro j hj
    have ok : Safe (RingRows.addr j) := by
      right; right; right; left
      simp only [RingRows.addr,w,BitVec.toNat_ofNat]
      omega
    rw [f _ ok]
    exact p.rows j hj
  · change (extractByte (v.getMem 5160) 6).toNat = _
    rw [f 5160 (by decide)]
    exact p.last

theorem Params.count (p : Params A s) (hj : j < 45) : degree s j = Forward.rowCap j := by
  have eq := (p.rows j hj.le).degree
  rw [if_neg hj.ne] at eq
  rw [degree,Forward.rowCap,if_neg hj.ne,if_neg hj.ne,eq]

theorem Params.small (p : Params A s) (hj : j ≤ 45) : degree s j < 64 := by
  rcases eq_or_lt_of_le hj with rfl|lt
  · change 35 < 64; decide
  · rw [p.count lt,Forward.rowCap,if_neg lt.ne]
    unfold cap
    split_ifs <;> decide

theorem Params.mate (p : Params A s) (hj : j ≤ 45) :
    siblingTag s j = w (initial (other A j) j + 256*Forward.value A j) := by
  rw [siblingTag,serial,(p.rows j hj).sib,(p.rows j hj).value]
  rfl

theorem Params.guard (p : Params A s) :
    guardTag s 45 = w (initial (active A 45) 45 + 256*(Forward.value A 46+13)) := by
  rw [guardTag,guard_serial,(p.rows 45 le_rfl).own,p.last]
  rfl

#print axioms params
#print axioms Params.move
#print axioms Params.count
#print axioms Params.small
#print axioms Params.mate
#print axioms Params.guard
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
