import SignLogCapChildRingRange2752
import SignLogCapChildRingColumns2752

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
open LogCharge (allowance one_row setup_exact siblingTag guardTag)

theorem swapRadix (x : s.pc = pc 209) (run : Steps image s 9 9 t) :
    t.getReg .x3 = s.getReg .x3 := by
  have a := symRun_sound swap (here 209 9 (by decide)) s x True.intro
  have endAt : t = swap.res.toState s := Row2.LogCharge.same_end run a
  rw [endAt]
  rfl

theorem memKeep (same : t.mem = s.mem) : Preserved s t :=
  offRecords fun _ _ _ => by rw [MachineState.getMem,same]; rfl

theorem row (h : Hash) (hp : s.pc = pc 63) (hj : j < 45) (lo : 1 ≤ j) (r : Start d (j+1) s)
    (ok : InRange d s) (rad : j+1 ≠ 45 → s.getReg .x3 = 131) :
    let b := width d (j+1) * (1+degree s (j+1))
    ∃ t, Charge h s t b (allowance 1 b) ∧
      t.pc = (if 2 ≤ j then pc 63 else pc 218) ∧ Start d j t ∧ Frame s t ∧
      t.getReg .x3 = 131 ∧ Preserved s t ∧ Stored t (j+2) ∧ (j+1 = 45 → Stored t 0) := by
  intro b
  obtain ⟨u,k,a,bound,pu,ru,mem,tags⟩ := setup_exact hp r (by omega)
  obtain ⟨v,body⟩ := columns h (by omega) ru (ok.start tags rad)
    (pu.trans (if_pos (width_pos _ _)).symm) (width d (j+1)) (Nat.zero_add _)
  obtain ⟨t,c,pt,rt,out⟩ := finish body.done hj body.site
  have g : Frame s u := fun _ _ => by rw [MachineState.getMem,mem]; rfl
  have q : Frame v t := fun _ _ => by rw [MachineState.getMem,out]; rfl
  have first := Charge.steps h a (by rw [hp]; decide) (by rw [hp]; decide) (by omega)
  have last := Charge.steps h c (by rw [body.done]; decide) (by rw [body.done]; decide) (by decide)
  have run := (first.trans body.run).trans last
  rw [Nat.zero_add,Nat.add_zero] at run
  refine ⟨t,run.weaken (one_row (width_max _ _) bound),pt,rt,(g.trans body.frame).trans q,
    (swapRadix body.done c).trans (body.rad (.inl (width_pos _ _))),
    ((memKeep mem).trans body.keep).trans (memKeep out),?_,?_⟩
  · apply memKeep out _ (by omega)
    apply body.sibling _ (Nat.zero_le _) (ok.sibling _ (by omega) (by omega)) _
      (ok.digit _ (by omega) (by omega))
    rw [tags.want,siblingTag,serial]
  · intro eq
    apply memKeep out _ (by decide)
    have lastCol := ok.owner
    rw [eq] at body tags
    apply body.guard _ (Nat.zero_le _) lastCol ((s.getByte 5166).toNat+13)
    · change (s.getByte 5166).toNat+13 ≤ 35
      have := ok.guard
      omega
    · rw [tags.guard,if_pos rfl,guardTag,guard_serial]

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
