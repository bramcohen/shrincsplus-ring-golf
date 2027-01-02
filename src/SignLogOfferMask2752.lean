import SignLogOfferCounter2752
import SignUpperCallback
import StepsVerificationPaths

/-! See docs/reduction/SignLogOfferBody2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer

open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} (z : Signer.Scan.Attached.Layer)


open HT0Screen UpperScreen
variable {entry : MachineState} {i : Nat} {l : UpperScreen.Layer}

theorem resetMask {n c : Nat} (pc : s.pc = resetPC l)
    (run : Steps program s n c t) (le : n ≤ 1) : Travel z s n c t := by
  refine moved z (count := 1) (p := resetPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem testMask {n c : Nat} (pc : s.pc = maskPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := maskPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem pairScreen (l : Layer) (pc : s.pc = rowsPC l)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra l)) (init : s.getReg .x14 = 0) :
    ∃ t, Travel z s (pairsCost l (digits s)) (pairsCost l (digits s)) t ∧
      t.pc = maskPC l ∧ Keeps s t ∧ t.getReg .x14 = pairMask l (digits s) := by
  let rows := tableCode 0 (table l)
  have old : CodeAt (slice (rowsPC l) rows) (rowsPC l) rows :=
    slice_at (by cases l <;> decide) (by cases l <;> decide)
      (by unfold rows; cases l <;> decide)
  have placed : CodeAt SignerLog.image (rowsPC l) rows := by
    unfold rows
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ w : MachineState, (rowsPC l).toNat ≤ w.pc.toNat →
      w.pc.toNat < (rowsPC l).toNat + 4 * rows.length → ¬ stop z w := by
    intro w lo hi
    have band := And.intro lo hi
    unfold rows at band
    rintro (e|e|e) <;> rw [e] at band <;> cases z <;> cases l <;> exact absurd band (by decide)
  obtain ⟨t,r,here,keep,value⟩ := table_run_in (n := 0) (rs := table l) (extra := extra l) (by cases l <;> decide)
    pc ptr old (by cases l <;> decide) (by cases l <;> decide)
  rw [init] at value
  obtain ⟨steps,q⟩ := slice_run placed clear r
  exact ⟨_,⟨le_rfl,steps,q⟩,here.trans (by cases l <;> rfl),keep,value⟩

theorem screened (l : Layer) (atPC : entry.pc = entryPC l) :
    ∃ t, Travel z entry (UpperScreen.screeningCost l (digits entry)) (UpperScreen.screeningCost l (digits entry)) t ∧
      Restored entry t ∧ t.pc = if passed l (digits entry) then maskPC l + 8 else refusePC l := by
  obtain ⟨s,a,keep,ptr,last⟩ := countScreen z l atPC
  unfold UpperScreen.screeningCost
  by_cases few : countBelow l (digits entry) (UpperScreen.size l) < UpperScreen.size l - 2
  · rw [if_pos few] at last
    have bad : ¬passed l (digits entry) := fun h => (not_lt.mpr h.1) few
    rw [if_pos few,if_neg bad]
    exact ⟨_,a,keep,last⟩
  rw [if_neg few] at last
  rw [if_neg few]
  have b := resetMask z last (UpperScreen.clear l last) le_rfl
  let v := (s.setReg .x14 0).setPC (rowsPC l)
  have ds : digits v = digits entry := keep.digits_eq
  obtain ⟨t,r,atEnd,out,m⟩ := pairScreen (s := v) z l rfl ptr rfl
  rw [ds] at r m
  obtain ⟨u,q,final,eq⟩ := compareMask l atEnd
  have q := testMask z atEnd q le_rfl
  have frame := out.trans final
  refine ⟨_,(((a.trans b).trans r).trans q).of_eq (by omega) (by omega),
    ⟨frame.link.trans keep.link,frame.base.trans keep.base,fun x => (frame.mem x).trans (keep.mem x)⟩,?_⟩
  have good : passed l (digits entry) ↔ pairMask l (digits entry) = full l :=
    and_iff_right (not_lt.mp few)
  simp only [eq,m,bne_iff_ne,ne_eq,ite_not,good]

#print axioms screened
end Alias29.U2752.SignerLog.Scan.OfferPath
