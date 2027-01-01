import SignLogLivePrefix2752
import SignLogWalkWrites2752
import SignLogHT3Span2752
import SignLogIndexedBootRange2752
import HT3FinalPair2752

/-! First loaded seek to the actual return. See SignLogLiveWalk2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open HT3Clear (restricted restrict_code)
open Scan.CapBootRange (either)
open Scan.TargetStages.Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem liveCall : TopCall.Code restricted 0x5808 :=
  ⟨restrict_code TopCall.signer.enter (by decide) (by decide),
   restrict_code TopCall.signer.exit (by decide) (by decide)⟩

theorem liveBlocks : HT3.Matched.Blocks restricted 0x5808 :=
  ⟨restrict_code HT3.Matched.signer.hash (by decide) (by decide),
   restrict_code HT3.Matched.signer.twins (by decide) (by decide),
   restrict_code HT3.Matched.signer.scan (by decide) (by decide),
   restrict_code HT3.Matched.signer.batch.batch (by decide) (by decide),
   restrict_code (show CodeAt Signer.image (TopCombine.loc 0x5808 318) TopCombine.code from
     TopCombine.signer) (by decide) (by decide)⟩

theorem liveSite (s : MachineState) (i : Instruction) (op : fetch restricted s = some i) :
    ¬ either s ∧ fetch image s = some i := by
  obtain ⟨inside,eq⟩ := HT3Clear.forced (s := s) (by rw [op]; simp)
  refine ⟨?_, (HT3Clear.fetch_eq inside).trans (eq.symm.trans op)⟩
  have lo := inside.1
  rintro (pc|pc) <;> rw [pc] at lo <;> exact absurd lo (by decide)

/-- Retain the actual scan indices on the late hit and the offer on the early one. -/
def WalkReturn (h : Hash) (r t : MachineState) : Prop :=
  BootEvents h r t ∧ t.pc = 0x1010 ∧ t.getReg .x2 = r.getReg .x2 ∧
    (t.getReg .x10 ≠ 0 →
      EarlyOffer r t 0x1010 ∨
      ∃ s m n i j, HT3.Last.Ready s 0x5808 0x1010 m n ∧
        RootRows s m n ∧ HT3.Root.Accepted s t 0x1010 m n i j)

variable {r s : MachineState} {h : Hash} {seed : BitVec 128} {sp : Word}

theorem terminalLive (h : Hash) (pre : AtScanOrReturned h 0x5808 0x1010 r s) :
    LiveSegment restricted h (WalkReturn h r) s 0 412807025 := by
  rcases pre with ⟨written,scan|direct⟩
  · obtain ⟨stack,m,n,ml,nl,ready,rows⟩ := scan
    have bound : (8*n+6)*m+15 ≤ 412807025 :=
      Nat.add_le_add_right (Nat.mul_le_mul (show 8*n+6 ≤ 8*7183+6 by omega) ml) 15
    obtain ⟨x,sel⟩ := HT3.Last.pick s m n
    rcases sel with ⟨miss,_⟩|⟨i,j,hit,_⟩
    · obtain ⟨t,run,out⟩ := HT3.Root.miss liveBlocks.batch liveCall ready.toReady miss
      have done : WalkReturn h r t :=
        ⟨written.read out.mem,out.pc.trans (by decide),
          (out.regs .x2 (by decide)).trans stack,fun ok => (ok out.flag).elim⟩
      exact (LiveSegment.steps run (.next done)).weaken le_rfl
        (by unfold HT3.Root.missCost; omega)
    · obtain ⟨t,run,out⟩ := HT3.Root.accept liveBlocks.batch liveCall ready.toReady hit (ready.aligned i j hit)
      have done : WalkReturn h r t :=
        ⟨written.read out.mem,out.pc.trans (by decide),
          (out.regs .x2 (by decide)).trans stack,fun _ => .inr ⟨s,m,n,i,j,ready,rows,out⟩⟩
      exact (LiveSegment.steps run (.next done)).weaken le_rfl
        ((HT3.Root.success_le hit).trans bound)
  · obtain ⟨v,out,stack,rest⟩ := direct
    have done : WalkReturn h r s := ⟨written,out.pc.trans (by decide),
          (out.regs .x2 (by decide)).trans stack,fun _ => .inl ⟨v,out,stack,rest⟩⟩
    exact (LiveSegment.next done).weaken le_rfl (Nat.zero_le _)

theorem loadedReturn (a : HT3.Launch.Loaded .sign h seed 0x1010 sp r) :
    ∃ t n, WalkReturn h r t ∧ n ≤ 4087765940 ∧ Prefix image h either r t n := by
  have path := walk_loaded_writes liveBlocks.scan liveBlocks.hash liveBlocks.twins
    liveBlocks.batch.batch liveBlocks liveCall a
  exact (path.bind (fun _ pre => terminalLive h pre)).toPrefix liveSite

#print axioms liveCall
#print axioms liveBlocks
#print axioms liveSite
#print axioms terminalLive
#print axioms loadedReturn
end Alias29.U2752.SignerLog.HT3Walk
