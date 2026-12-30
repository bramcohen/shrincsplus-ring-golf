import SignLogCapLowerCalls2752
import SignLogCapFreshDraw2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC count)
open LogHeads (scanPC)
open LogHeads.FreshDraw (CapSeekWindow RootState drawChild peerChild reload_resumed_with_step)
open TopSeek (word first Kept)
open LogHeads.Scan (Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t : MachineState} {j k n m step : ℕ} {p d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

theorem lower_window (l : Layer) : CapSeekWindow SignerLog.image (seekPC l) := by
  constructor <;> cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem read_cursor (root : s.getReg .x4 = 0x92040) :
    TopSeek.word s 0x92040 28 = saved s := by
  rw [TopSeek.word_eq_getWord32 (by decide),saved,cur,root]
  rfl

theorem Room.tag (r : Room l j p) (hi : j < count l) :
    accessValid (p+24) 4 = true := by
  have h := r.bounds hi
  have a := r.align
  have num : (p+24).toNat = p.toNat+24 := by
    rw [BitVec.toNat_add,show (24 : Word).toNat = 24 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> rw [num] <;> (try unfold MEMORY_BYTES) <;> omega

structure OnScan (l : Layer) (step : ℕ) (s : MachineState) : Prop where
  pc : s.pc = scanPC l
  state : RootState s 0x92040 step
  atRoot : s.getReg .x4 = 0x92040
  draw : s.getReg .x9 = drawChild 0x92040 step
  peer : s.getReg .x8 = peerChild 0x92040 step
  index : s.getReg .x13 = BitVec.ofNat 64 step
  side : s.getReg .x14 = BitVec.ofNat 64 (step%2)
  tag : accessValid (s.getReg .x20 + 24) 4 = true
  limit : saved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true

theorem reload (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (pc : s.pc = seekPC l) (state : RootState s 0x92040 step)
    (root : s.getReg .x4 = 0x92040) (hold : Held s (live l j n) xs d)
    (base : first s (drawChild 0x92040 step) = lists l k) (lt : step/2 < m) :
    ∃ t, Steps SignerLog.image s 19 19 t ∧ Kept s t ∧ OnScan l step t ∧
      t.getReg .x20 = record l k (step/2) ∧ Resident l j n t ps ends ∧
      Resident l k m t qs rest ∧ Held t (live l j n) xs d := by
  have nz : TopSeek.word s 0x92040 28 ≠ 0 := by rw [read_cursor root]; exact hold.nz
  obtain ⟨t,run,here,st,pos,draw,peer,index,side,ptr,keep⟩ :=
    reload_resumed_with_step (lower_window l) pc state root nz
  rw [base] at ptr
  have recEq : t.getReg .x20 = record l k (step/2) := ptr
  have eq : saved t = saved s := by
    simp only [saved,cur,pos,root,LogHeads.Append.pointer,WordMem.getWord32_eq,
      MachineState.getMem,keep.mem]
  have held : Held t (live l j n) xs d := hold.frame eq (by
    intro x hx
    simp only [LogHeads.Append.pointer,WordMem.getWord32_eq,MachineState.getMem,keep.mem])
  refine ⟨t,run,keep,⟨here.trans (by cases l <;> rfl),st,pos,draw,peer,index,side,?_,
    fun z => (held.nz z).elim⟩,recEq,a.mem keep.mem,b.mem keep.mem,held⟩
  exact (room_live b.valid b.size ⟨step/2,lt,recEq⟩).tag b.valid

#print axioms lower_window
#print axioms read_cursor
#print axioms Room.tag
#print axioms reload
end Alias29.U2752.LogHeap.Meter
