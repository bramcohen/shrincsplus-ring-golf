import SignLogCapChildRingChain2752
import SignLogRingLaunch2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)

structure StartOK (s : MachineState) (j : Nat) : Prop where
  pair : s.getReg .x31 = 0 → s.getReg .x3 = 131
  miss : s.getReg .x31 ≠ 0 → ∀ i, i < 2049 → w (Base i j + 256*34) ≠ s.getReg .x29

structure Begun (h : Hash) (s t : MachineState) (b n : Nat) : Prop where
  run : Charge h s t 1 54
  saved : Hold s t
  atPC : t.pc = pc 193
  base : t.getReg .x4 = w b
  serial : t.getReg .x28 = w (b+256*n)
  value : Current t b n
  keep : Preserved s t

theorem beginColumn (h : Hash) (l : Site d j i n s) (x : s.pc = pc 91) :
    Charge h s (enter.res.toState s) 0 3 ∧ Hold s (enter.res.toState s) ∧
    (enter.res.toState s).pc = (if s.getReg .x31 = 0 then pc 119 else pc 94) ∧
    (enter.res.toState s).getReg .x4 = w (Base i j) := by
  have a := symRun_sound enter (here 91 3 (by decide)) s x True.intro
  refine ⟨Charge.steps (n := 3) h a (by rw [x];decide) (by rw [x];decide) (by decide),
    ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,?_,?_⟩
  · change (if s.getReg .x31 == 0 then pc 119 else pc 94) = _
    simp only [beq_iff_eq]
  · change (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = _
    rw [l.index,l.base,factor,w_shl,w_add,Base]

theorem beginRun (h : Hash) (l : Site d j i n s) (x : s.pc = pc 91)
    (ok : StartOK s j) (hi : i < width d j) :
    ∃ t, Begun h s t (Base i j) n := by
  obtain ⟨a,f,p,base⟩ := beginColumn h l x
  let m := enter.res.toState s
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
    obtain ⟨run,call,off⟩ := LogCharge.pair_exact pu port h
    have lu := Charge.steps h iu (by rw [p]; decide) (by rw [p]; decide) (by omega)
    have r : u.getReg .x3 = 131 := mu.radix.trans (ok.pair zero)
    have bound := pairBound (answer h (pair.res.toState u)) port.output r
    have keep : Preserved s u := offRecords fun _ _ _ => by rw [MachineState.getMem,mu.mem]; rfl
    exact ⟨_,((a.trans lu).trans run).weaken (by omega),left.trans call.toHold,call.next,
      call.base.trans (bu.trans base),call.tag.trans tag,⟨bound.widen,fun _ => bound,.inl r⟩,
      keep.trans (offPacket off)⟩
  next nonzero =>
    rw [if_neg nonzero] at p
    obtain ⟨run,call,off⟩ := LogCharge.seed_exact p (f.port l.port) h
    have bound := seedBound (answer h (seed.res.toState m))
    have all := f.trans call.toHold
    refine ⟨_,(a.trans run).weaken (by omega),all,call.next,call.base.trans base,?_,
      ⟨bound.widen,fun _ => bound,.inr ⟨rfl,choice,?_⟩⟩,offPacket off⟩
    · rw [call.tag,base,choice,w_add]
    · rw [all.reg .x29 (by decide)]
      exact ok.miss nonzero i sm

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
