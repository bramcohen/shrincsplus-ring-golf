import SignLogOfferMask2752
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

theorem rejectAt {n c : Nat} (pc : s.pc = refusePC l)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := refusePC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnYes {n c : Nat} (pc : s.pc = maskPC l + 8)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := maskPC l + 8) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnNo {n c : Nat} (pc : s.pc = noPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := noPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnStop {n c : Nat} (pc : s.pc = refusePC l + 20)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := refusePC l + 20) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem finishScreen (l : Layer) (atPC : entry.pc = entryPC l) (base : entry.getReg .x2 = 0x18d0)
    (even : (entry.getReg .x31).toNat % 2 = 0) :
    ∃ t, Travel z entry (UpperScreen.cost l (digits entry)) (UpperScreen.cost l (digits entry)) t ∧ Done l entry t := by
  obtain ⟨s,r,out,last⟩ := screened z l atPC
  have h : (s.getReg .x1).toNat % 2 = 0 := by rw [out.link,even]
  unfold UpperScreen.cost
  by_cases yes : passed l (digits entry)
  · rw [if_pos yes] at last ⊢
    refine ⟨_,r.trans (returnYes z last (finish last h (.inr (.inl rfl)) (yes_at l)) le_rfl),
      ⟨out.link,out.link,out.base,?_,?_⟩⟩
    · rw [UpperScreen.answer,if_pos yes]; rfl
    · intro a
      simp only [yes,not_true_eq_false,and_false,if_false]
      exact out.mem a
  rw [if_neg yes] at last ⊢
  obtain ⟨u,q,exit,link,b,mem⟩ := refused l last (out.base.trans base)
  have q := rejectAt z last q le_rfl
  have link' := link.trans out.link
  have e : (u.getReg .x1).toNat % 2 = 0 := by rw [link,h]
  rw [out.mem] at exit
  have f (a : Word) : u.getMem a =
      if a = 0x18f8 ∧ ¬passed l (digits entry) then entry.getMem 0x18f8 + 1 else entry.getMem a := by
    simp only [yes,not_false_eq_true,and_true,mem,out.mem]
  by_cases more : (entry.getMem 0x18f8 + 1).toNat < 14
  · rw [if_pos more] at exit
    refine ⟨_,r.trans (q.trans (returnNo z exit (finish exit e (.inl rfl) (no_at l)) le_rfl)),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [UpperScreen.answer,if_neg yes,if_pos more]; rfl
  · rw [if_neg more] at exit
    refine ⟨_,r.trans (q.trans (returnStop z exit (finish exit e (.inr (.inr rfl)) (stop_at l)) le_rfl)),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [UpperScreen.answer,if_neg yes,if_neg more]; rfl

#print axioms finishScreen
end Alias29.U2752.SignerLog.Scan.OfferPath
