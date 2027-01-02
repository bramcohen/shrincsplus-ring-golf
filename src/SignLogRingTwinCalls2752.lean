import SignLogRingReplies2752
import Alias29Query
import SignLogRingWalk2752
import SignLogRingCompared2752
import SignLogRingCalls2752
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000
variable {s t : MachineState}

theorem query (l : Port s) (r : Port t)
    (same : ∀ i : ℕ, i < 8 → t.getMem (4096 + w (8*i)) = s.getMem (4096 + w (8*i))) :
    hashInput t = hashInput s := by
  let words := fun i => s.getMem (4096 + w (8*i))
  exact (hashInput_eq_mkQuery t 4096 1 le_rfl words r.input r.len (by decide) (by decide) same).trans
    (hashInput_eq_mkQuery s 4096 1 le_rfl words l.input l.len (by decide) (by decide)
      (fun _ _ => rfl)).symm

theorem seedQ (l : Port s) (r : Port t)
    (hdr : t.getMem 4096#64 = s.getMem 4096#64) (pad : t.getMem 4112#64 = s.getMem 4112#64)
    (low : t.getMem 16#64 = s.getMem 16#64) (high : t.getMem 24#64 = s.getMem 24#64)
    (base : t.getReg .x4 = s.getReg .x4) :
    hashInput (seed.res.toState t) = hashInput (seed.res.toState s) := by
  apply query (s := seed.res.toState s) (t := seed.res.toState t) ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩
  intro j hj
  interval_cases j <;> simp [w,Result.toState_getMem,seed.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.input,r.input,hdr,pad,low,high,base]

theorem pairQ (l : Port s) (r : Port t)
    (hdr : t.getMem 4096#64 = s.getMem 4096#64) (pad : t.getMem 4112#64 = s.getMem 4112#64)
    (serial : t.getReg .x28 = s.getReg .x28)
    (e13 : t.getReg .x13 = s.getReg .x13)
    (e14 : t.getReg .x14 = s.getReg .x14)
    (e15 : t.getReg .x15 = s.getReg .x15)
    (e16 : t.getReg .x16 = s.getReg .x16)
    (e17 : t.getReg .x17 = s.getReg .x17)
    (e18 : t.getReg .x18 = s.getReg .x18) :
    hashInput (pair.res.toState t) = hashInput (pair.res.toState s) := by
  apply query (s := pair.res.toState s) (t := pair.res.toState t)
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩
  intro j hj
  interval_cases j <;> simp [w,Result.toState_getMem,pair.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.input,r.input,hdr,pad,serial,e13,e14,e15,e16,e17,e18]

theorem linkQ (l : Port s) (r : Port t)
    (hdr : t.getMem 4096#64 = s.getMem 4096#64) (pad : t.getMem 4112#64 = s.getMem 4112#64)
    (serial : t.getReg .x28 = s.getReg .x28)
    (e13 : t.getReg .x13 = s.getReg .x13)
    (e14 : t.getReg .x14 = s.getReg .x14)
    (e15 : t.getReg .x15 = s.getReg .x15) :
    hashInput (link.res.toState t) = hashInput (link.res.toState s) := by
  apply query (s := link.res.toState s) (t := link.res.toState t)
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩
  intro j hj
  interval_cases j <;> simp [w,Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.input,r.input,hdr,pad,serial,e13,e14,e15]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.RingMeta (Ordinary SameInputs SameRows)
open Alias29.U2752.SignerLog.Scan (Seeded retryExtra)
open Alias29.U2752.SignerLog.Scan.TargetStages (owner_seed ownerStart)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Attached.Route (Ring)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

structure Common (s t : MachineState) : Prop where
  header : t.getMem 4096 = s.getMem 4096
  pad : t.getMem 4112 = s.getMem 4112
  height : t.getMem 4376 = s.getMem 4376
  rows : SameRows s t
  guard : t.getByte 5166 = s.getByte 5166
  low : t.getMem 16 = s.getMem 16
  high : t.getMem 24 = s.getMem 24

variable {s t u v entry old d z : MachineState} {n k : ℕ} {p : Place}

theorem Common.start (eq : SameInputs s t) (guard : t.getByte 5166 = s.getByte 5166)
    (seed : Seeded entry s) (seed' : Seeded entry t) (l : Ordinary s u) (r : Ordinary t v) :
    Common u v := by
  have keep (x : Word) (hx : x = 4376 ∨ x = 5160 ∨ x = 16 ∨ x = 24) :
      v.getMem x = t.getMem x ∧ u.getMem x = s.getMem x := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      exact ⟨r.outside _ (by decide) (by decide) (by decide),
        l.outside _ (by decide) (by decide) (by decide)⟩
  obtain ⟨head,rows⟩ := eq.ordinary l r
  refine ⟨head,r.pad.trans l.pad.symm,?_,rows,?_,?_,?_⟩
  · obtain ⟨a,b⟩ := keep 4376 (by decide)
    exact a.trans (eq.height.trans b.symm)
  · obtain ⟨a,b⟩ := keep 5160 (by decide)
    change extractByte (v.getMem 5160) 6 = extractByte (u.getMem 5160) 6
    rw [a,b]
    exact guard
  · obtain ⟨a,b⟩ := keep 16 (by decide)
    rw [a,b,seed' _ (.inl rfl),seed _ (.inl rfl)]
  · obtain ⟨a,b⟩ := keep 24 (by decide)
    rw [a,b,seed' _ (.inr rfl),seed _ (.inr rfl)]

theorem Common.move (eq : Common s t) (l : Frame s u) (r : Frame t v) : Common u v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r 4096 (by decide),l 4096 (by decide),eq.header]
  · rw [r 4112 (by decide),l 4112 (by decide),eq.pad]
  · rw [r 4376 (by decide),l 4376 (by decide),eq.height]
  · intro i hi j hj
    have := Stores.RingMeta.slot_nat hi
    have safe : Safe (Stores.RingMeta.slot i) := by unfold Safe; omega
    rw [r _ safe,l _ safe,eq.rows i hi j hj]
  · change extractByte (v.getMem 5160) 6 = extractByte (u.getMem 5160) 6
    rw [r 5160 (by decide),l 5160 (by decide)]
    exact eq.guard
  · rw [r 16 (by decide),l 16 (by decide),eq.low]
  · rw [r 24 (by decide),l 24 (by decide),eq.high]

theorem paid_start (ring : Ring retryExtra old d p n k s) (base : Seeded entry old)
    (other : Seeded entry z) (sa : Salt) (a : BitVec 256) (target : ℕ)
    (eq : SameInputs s (ownerStart z sa a p target))
    (guard : (ownerStart z sa a p target).getByte 5166 = s.getByte 5166)
    (l : Ordinary s u) (r : Ordinary ((ownerStart z sa a p target).setPC 0x69cc) v) :
    Common u v := by
  have first : Seeded entry s :=
    fun x hx => (ring.extra x (.inl (.inr (.inl hx)))).trans (base x hx)
  exact Common.start (t := (ownerStart z sa a p target).setPC 0x69cc)
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩ guard first
    (owner_seed other sa a p target) l r
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
open LogCharge (OffPacket seed_exact pair_exact link_exact)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Both (h : Hash) (s t u v : MachineState) (serial : Word) (cost : Nat) : Prop where
  left : Charge h s u 1 cost
  right : Charge h t v 1 cost
  l : Called s u serial
  r : Called t v serial
  frame : OffPacket s u
  other : OffPacket t v
  common : Common u v
  value : Value u v

variable {s t : MachineState}

theorem seeds (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 94) (y : t.pc = pc 94)
    (eq : Common s t) (base : t.getReg .x4 = s.getReg .x4) :
    ∃ u v, Both h s t u v (s.getReg .x4 + w (256*35)) 24 := by
  obtain ⟨a,b,c⟩ := seed_exact x l h
  obtain ⟨d,e,f⟩ := seed_exact y r h
  rw [base] at e
  have same := seedQ l r eq.header eq.pad eq.low eq.high base
  have ans := reply (s := seed.res.toState s) (t := seed.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,a,d,b,e,c,f,eq.move b.mem e.mem,ans.seed_value⟩

theorem pairs (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 136) (y : t.pc = pc 136)
    (eq : Common s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t)
    (e16 : t.getReg .x16 = s.getReg .x16) (e17 : t.getReg .x17 = s.getReg .x17)
    (e18 : t.getReg .x18 = s.getReg .x18) :
    ∃ u v, Both h s t u v (s.getReg .x28) 34 := by
  obtain ⟨a,b,c⟩ := pair_exact x l h
  obtain ⟨d,e,f⟩ := pair_exact y r h
  rw [serial] at e
  have same := pairQ l r eq.header eq.pad serial first.low first.mid first.high e16 e17 e18
  have ans := reply (s := pair.res.toState s) (t := pair.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,a,d,b,e,c,f,eq.move b.mem e.mem,ans.pair_value first.radix⟩

theorem links (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 168) (y : t.pc = pc 168)
    (eq : Common s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t) :
    ∃ u v, Both h s t u v (s.getReg .x28 - 256) 27 := by
  obtain ⟨a,b,c⟩ := link_exact x l h
  obtain ⟨d,e,f⟩ := link_exact y r h
  rw [serial] at e
  have same := linkQ l r eq.header eq.pad serial first.low first.mid first.high
  have ans := reply (s := link.res.toState s) (t := link.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,a,d,b,e,c,f,eq.move b.mem e.mem,ans.link_value first.radix⟩
end
end Alias29.U2752.Signer.Scan.RingRows.Twin
