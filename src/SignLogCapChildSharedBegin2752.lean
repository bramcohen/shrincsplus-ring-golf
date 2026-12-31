import SignLogCapChildSharedSeed2752
import SignLogCapChildSharedPair2752
import SignLogCapChildSharedReply2752
import SignLogCapChildRingBegin2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

structure Begun (h : Hash) (s t : MachineState) (b n : Nat) : Prop where
  run : SharedRun h s t 1 54
  saved : Hold s t
  atPC : t.pc = pc 193
  base : t.getReg .x4 = w b
  serial : t.getReg .x28 = w (b+256*n)
  value : Current t b n
  keep : Preserved s t

theorem beginRun (h : Hash) (hdr : Tagged s) (low : 2 ≤ j) (high : j ≤ 45) (l : Site d j i n s) (x : s.pc = pc 91)
    (ok : StartOK s j) (hi : i < width d j) :
    ∃ t, Begun h s t (Base i j) n := by
  obtain ⟨_,f,p,base⟩ := beginColumn h l x
  let m := enter.res.toState s
  have a : SharedRun h s m 0 3 := fun g _ => (beginColumn g l x).1
  have sm := lt_of_lt_of_le hi (width_max d j)
  have choice := l.choice
  split at choice
  next zero =>
    rw [if_pos zero] at p
    have ls := l.keep f
    obtain ⟨u,k,iu,ku,pu,bu,su,fu,mu⟩ := LogCharge.children_exact p ls.limit
      (by rw [ls.src]; exact buffer_ok _) sm ls.index
    have tag : u.getReg .x28 = w (Base i j+256*n) := by
      rw [su,base,show m.getReg .x24 = w (256*n) from choice,w_add]
    have left := f.trans fu
    have port := left.port l.port
    obtain ⟨_,call,off⟩ := LogCharge.pair_exact pu port h
    have run : SharedRun h u (readPair.res.toState (answer h (pair.res.toState u))) 1 34 :=
      via (after := readPair.res.toState) (state := fun q => answer q (pair.res.toState u))
        (fun q => (LogCharge.pair_exact pu port q).1)
        (fun _ eq => pairAnswer (hdr.move left.mem) port tag low high sm l.bound eq)
    have lu := SharedRun.steps h iu (by rw [p]; decide) (by rw [p]; decide) (by omega)
    have r : u.getReg .x3 = 131 := mu.radix.trans (ok.pair zero)
    have bound := pairBound (answer h (pair.res.toState u)) port.output r
    have keep : Preserved s u := offRecords fun _ _ _ => by rw [MachineState.getMem,mu.mem]; rfl
    exact ⟨_,((a.trans lu).trans run).weaken (by omega),left.trans call.toHold,call.next,
      call.base.trans (bu.trans base),call.tag.trans tag,⟨bound.widen,fun _ => bound,.inl r⟩,
      keep.trans (offPacket off)⟩
  next nonzero =>
    rw [if_neg nonzero] at p
    obtain ⟨_,call,off⟩ := LogCharge.seed_exact p (f.port l.port) h
    have tag : m.getReg .x4 + w (256*35) = w (Base i j + 256*35) := by rw [base,w_add]
    have run : SharedRun h m (readSeed.res.toState (answer h (seed.res.toState m))) 1 24 :=
      via (after := readSeed.res.toState) (state := fun q => answer q (seed.res.toState m))
        (fun q => (LogCharge.seed_exact p (f.port l.port) q).1)
        (fun _ eq => seedAnswer (hdr.move f.mem) (f.port l.port) tag low high sm (by decide) eq)
    have bound := seedBound (answer h (seed.res.toState m))
    have all := f.trans call.toHold
    refine ⟨_,(a.trans run).weaken (by omega),all,call.next,call.base.trans base,?_,
      ⟨bound.widen,fun _ => bound,.inr ⟨rfl,choice,?_⟩⟩,offPacket off⟩
    · rw [call.tag,base,choice,w_add]
    · rw [all.reg .x29 (by decide)]
      exact ok.miss nonzero i sm

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
