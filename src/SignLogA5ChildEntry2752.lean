import SignLogA5PendingChild2752

/-! See SignLogA5PendingChild2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (rootTag)
open Uniform2752.JoinLabel (divisor Fits)
open TopHash (modulus residue mid)
open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open PathWindow.OwnerPair (oldNext atInsert insertAddr)
open TopHash (slot)
open OwnerMatched (request)
open TopSeek (loc)
open Issue (Prefix TracePrefix ownerStop)
open Stores.Owner.Heap (Active)
open Stores.Owner.LogRows (Tagged)
open Alias29.U2752.LogHeads.Append (pointer)

structure Pending (h : Height) (A c : ℕ → ℕ) (j : ℕ) (s u : MachineState) (a : BitVec 256) : Prop where
  layout : Layout h A c s
  ptr : s.getReg .x4 = framePtr j
  child : j = 2 ∨ j = 3
  room : endAt s j < limitAt s j
  pc : u.pc = h.seek+528
  index : u.getReg .x16 = BitVec.ofNat 64 (childTag a).val
  fresh : HT3.Matched.Fresh s (oldNext (rootTree h) u) a (c j) 128
  receipt : OwnerMatched.Receipt s (oldNext (rootTree h) u) a

theorem childEntry (oracle : Hash) (l : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (child : j = 2 ∨ j = 3) (room : endAt s j < limitAt s j)
    (pc : s.pc = loc h.seek 90) (ready : TopHash.PairReady s) (table : Table s (c j) 128) :
    ∃ u, Prefix image oracle ownerStop s u 42 ∧ TracePrefix oracle ownerStop s u 42 [request s] ∧
      Pending h A c j s u (oracle (request s)) := by
  rw [← ownerSeek h] at pc
  obtain ⟨u,path,trace,next,index,fresh,receipt⟩ := atInsert oracle pc ready table
  rw [insertAddr,ownerSeek] at next
  exact ⟨u,path,trace,l,ptr,child,room,next,index.trans (childIndex table.modEq _),fresh,receipt⟩

theorem Pending.fields (d : Pending h A c j s u a) :
    HT3.Matched.Record s u a 128 ∧ extractWord32 (u.getMem (slot s+24)) 1 = 0 := by
  obtain ⟨v,_,eq,e⟩ := d.fresh.saved
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> rw [← eq]
  · exact e.lo
  · exact e.hi
  · exact e.left
  · exact e.right
  · exact e.label
  · exact e.twin

theorem Pending.position (d : Pending h A c j s u a) :
    slot s = w (A j+32*c j) ∧ (A j+32*c j)%8 = 0 ∧
      0x104000 ≤ A j+32*c j ∧ A j+32*c j+32 ≤ 0x800000 := by
  have size : 3 < h.count := by cases h <;> decide
  have := d.child
  exact d.layout.free d.ptr (by omega) (by omega) d.room

theorem Pending.keep (d : Pending h A c j s u a) (z : Word)
    (out : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
    (gap : z.toNat < A j+32*c j ∨ A j+32*c j+32 ≤ z.toNat) :
    u.getMem z = s.getMem z := by
  obtain ⟨v,parsed,eq,e⟩ := d.fresh.saved
  obtain ⟨pos,_,_,max⟩ := d.position
  exact (e.mem z (by rw [eq,pos,small (by omega)]; exact gap)).trans (parsed.mem z out)

theorem Pending.regs (d : Pending h A c j s u a) (r : Reg)
    (hr : r ∉ TopHash.clobber) : u.getReg r = s.getReg r := by
  obtain ⟨v,parsed,_,e⟩ := d.fresh.saved
  have kept : r ∉ [.x8,.x9,.x16,.x19] := by
    intro bad
    apply hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl <;> decide
  have ne : r ≠ .x16 := by rintro rfl; exact hr (by decide)
  have eq := (e.kept r kept).trans (parsed.regs r hr)
  cases r <;> first | exact eq | exact absurd rfl ne

theorem Pending.tagged (d : Pending h A c j s u a) : Tagged u (slot s) ∧
    pointer u (slot s+28) = 0 ∧ Fit u (slot s) := by
  obtain ⟨pos,al,_,max⟩ := d.position
  obtain ⟨_,_,label,zero⟩ := readFields d.fields.1 d.fields.2 pos al max
  have add (k : ℕ) : w (A j+32*c j)+w k = w (A j+32*c j+k) := by
    unfold w
    rw [BitVec.ofNat_add]
  have add24 : w (A j+32*c j)+24 = w (A j+32*c j+24) := add 24
  have add28 : w (A j+32*c j)+28 = w (A j+32*c j+28) := add 28
  refine ⟨?_,?_,?_⟩
  · rw [Tagged,d.fields.1.lo,pointer,pos,add24]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((childTag a).isLt.trans (by decide : 128 < 2^64))]
    exact label.trans (childResidue a)
  · rw [pointer,pos,add28,zero]
    rfl
  · rw [Fit,d.fields.1.lo,d.fields.1.hi]
    exact (Stores.Cached.value_parent a).trans_lt (Stores.Cached.parent_lt a)

#print axioms childEntry
#print axioms Pending.fields
#print axioms Pending.position
#print axioms Pending.keep
#print axioms Pending.regs
#print axioms Pending.tagged
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
