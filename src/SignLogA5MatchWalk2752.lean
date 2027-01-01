import SignLogA5MatchGrow2752
import SignLogCapPairRun2752
import SignLogHeapRuleMatchRun2752

/-! See SignLogA5MatchWalk2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open OwnerMatched (request)
open Issue (Prefix TracePrefix ownerStop)
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open TopSeek (loc)
open PathWindow (layout_agree stored_agree)
open PathWindow.OwnerPair (pair_call' reply_new scan_new scanned_restore charge_le')
open PathWindow.Matched (restore_agree)

theorem joinPacketRow {pos : Place} (tag : (TopHash.header s).toNat % 4096 = 1536)
    (tree : (s.getMem 0x2008).toNat = Packets.pos pos) : Packets.w0 (request s) % 4096 = 1536 ∧
    Alias29.U2752.MaskClasses.row2752 (request s) = some (.leaf pos) := by
  have low : Packets.w0 (request s) % 4096 = 1536 := by
    rw [Packets.w0,request,TopHash.packet,query_word 1 le_rfl _ (by decide),TopHash.pairWords]
    exact tag
  refine ⟨low,Packets.join_row pos rfl (by omega) (by omega) ?_⟩
  rw [Packets.w1,request,TopHash.packet,query_word 1 le_rfl _ (by decide),TopHash.pairWords]
  exact tree

theorem joinAllowed {pos : Place} (tag : (TopHash.header s).toNat % 4096 = 1536)
    (tree : (s.getMem 0x2008).toNat = Packets.pos pos) : permitted (.leaf pos) (request s) := by
  obtain ⟨tagEq,eq⟩ := joinPacketRow tag tree
  exact Packets.permitted_of_some (by omega) eq

#print axioms joinPacketRow

theorem ownerSeek (h : Height) : (rootTree h).seek = h.seek := by cases h <;> rfl

theorem matchWalk (oracle : Hash) (pc : s.pc = loc h.seek 90)
    (ready : TopHash.PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    (mode : s.getReg .x7 = 0) :
    ∃ t k tw, Prefix image oracle ownerStop s t k ∧
      TracePrefix oracle ownerStop s t k [request s] ∧ k ≤ 7*n+55 ∧
      t.pc = loc h.seek 18 ∧ Stored s t (oracle (request s)) n m tw ∧
      TwinSpec s (oracle (request s)) n tw := by
  rw [← ownerSeek h] at pc ⊢
  obtain ⟨call,tr⟩ := pair_call' oracle pc ready
  obtain ⟨v,u,_,quiet,upc,f,r,A⟩ := reply_new pc ready table deep (oracle (request s))
  obtain ⟨x,y⟩ := quiet.sound oracle
  obtain ⟨t,k,last,trace,bound,done⟩ := scan_new oracle upc (layout_agree A f.layout)
  obtain ⟨tw,out,first,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  have next := ins.pc
  rw [OwnerMatched.destination,mode,if_pos rfl] at next
  refine ⟨t,_,tw,(call.trans x).trans last,(tr.trans y).trans trace,?_,
    (restore_agree v t).pc.trans next,stored_agree out (restore_agree v t),first⟩
  have := charge_le' (u.getReg .x7)
  omega

theorem WriteAt.safe (d : WriteAt h A c j s u a m p) (z : Word)
    (region : z.toNat < 0x1928 ∨ 0x10000 ≤ z.toNat ∧ z.toNat < 0x80000 ∨
      0x100000 ≤ z.toNat ∧ z.toNat < 0x101000 ∨ 0x800000 ≤ z.toNat) :
    u.getMem z = s.getMem z := by
  have := d.lo
  have := d.hi
  have := Stores.Owner.Heap.width h
  obtain ⟨pos,_,min,max⟩ := d.layout.free d.ptr (by omega) (by omega) d.room
  have ptr := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  refine d.out.keepAway z (by omega) (by rw [d.ptr]; intro e; rw [← e] at ptr; omega) ?_ ?_
  · rw [pos,small (by omega)]
    omega
  · intro i e eq
    have lt := d.out.twinLt i e
    obtain ⟨_,low,_,bound⟩ := d.layout.span (j := j) (by omega) (by omega) lt
    rw [d.layout.oldAddr d.ptr (by omega) (by omega) lt.le] at eq
    have be : (w (A j+32*i)+24).toNat = A j+32*i+24 := by
      change (w (A j+32*i)+w 24).toNat = _
      unfold w
      rw [BitVec.ofNat_add]
      exact small (by omega)
    rw [eq] at region
    omega

theorem WriteAt.stable (d : WriteAt h A c j s u a m p) : StableWords s u :=
  ⟨fun z hz => d.safe z (by unfold LogCap.OwnerPass.ownerRegion at hz; omega),
    d.safe _ (by decide),d.safe _ (by decide),d.safe _ (by decide)⟩

theorem WriteAt.copy (d : WriteAt h A c j s u a m p) : KeptCopy s u :=
  ⟨d.stable.quiet.low,fun v lo hi => d.safe v (by omega)⟩

#print axioms joinAllowed
#print axioms ownerSeek
#print axioms matchWalk
#print axioms WriteAt.safe
#print axioms WriteAt.stable
#print axioms WriteAt.copy
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
