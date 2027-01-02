import SignLogA5Copy2752

/-! The fixed menu clear writes flags without issuing queries.
See SignLogA5Rows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open RowWindow (Charge)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet)
variable {s t : MachineState} {c : ℕ}
theorem quietThree (h : Hash) (run : Steps Signer.image s 3 3 t)
    (entry : s.pc = 0x6d8c ∨ s.pc = 0x6d98) : Quiet h s t 3 := by
  obtain ⟨path,pre⟩ := short_run h run
    (by rcases entry with e|e <;> rw [e] <;> decide)
    (by rcases entry with e|e <;> rw [e] <;> decide) le_rfl
  exact .ofSteps path pre

private theorem quietFinal (h : Hash) (run : Steps Signer.image s 1 c t) (pc : s.pc = 0x6da4) :
    Steps image s 1 c t ∧ Prefix image h ownerStop s t 1 := by
  cases run with
  | step op step tail =>
    cases tail
    have ok : [(0x6da4,1)].all (Direct.valid (Direct.checked [(0x7164,1)])) := by decide +kernel
    have same := (Direct.fetched ok (by rw [pc]; decide) op).1
    have avoid : ¬ ownerStop s := by
      rintro (e|e) <;> rw [e] at pc <;> exact absurd pc (by decide)
    exact ⟨.step same step (.refl _),Prefix.ordinary avoid same step⟩

theorem quietJump (h : Hash) (run : Steps Signer.image s 1 1 t) (pc : s.pc = 0x6da4) :
    Quiet h s t 1 := by
  obtain ⟨path,pre⟩ := quietFinal h run pc
  exact .ofSteps path pre

#print axioms quietThree
#print axioms quietJump
end Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogMenu
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
open Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow (quietThree quietJump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

variable {s t u : MachineState} {i n : Nat} {h : Height}

private theorem quietEnd {k a b : Nat} (r : Steps image s k a t) (q : Steps image s k b u) :
    t = u := by
  induction r generalizing u b with
  | refl => cases q; rfl
  | @step s v t op k c f g _ ih =>
    cases q with
    | step fetch step tail =>
      rw [f] at fetch
      cases fetch
      rw [g] at step
      cases step
      exact ih tail

private theorem quietLoop (hash : Hash) (left : Nat) (lim : n ≤ 8192) (sum : i+left = n)
    (pc : s.pc = if i < n then 0x6d98 else 0x6da4)
    (cur : (s.getReg .x6).toNat = 0x80000 + 64*i)
    (bound : (s.getReg .x7).toNat = 0x80000 + 64*n) :
    ∃ t, Steps image s (3*left) (3*left) t ∧ Quiet hash s t (3*left) ∧ t.pc = 0x6da4 := by
  induction left generalizing s i with
  | zero =>
    exact ⟨_,.refl _,Quiet.refl,pc.trans (if_neg (by omega))⟩
  | succ left ih =>
    have code : CodeAt image 0x6d98 Menu.loopCode :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have flag : (s.getReg .x6 + 56).toNat = 0x80000 + 64*i + 56 := by
      rw [BitVec.toNat_add,cur,show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt (by omega)]
    have ok : Menu.turn.res.obligs s := by
      change accessValid (s.getReg .x6 + 56) 8 = true
      apply accessValid_of_nat
      · rw [flag]; unfold MEMORY_BYTES; omega
      · rw [flag]; omega
    have r := symRun_sound Menu.turn code s (pc.trans (if_pos (by omega))) ok
    have next : (s.getReg .x6 + 64).toNat = 0x80000 + 64*(i+1) := by
      rw [BitVec.toNat_add,cur,show (64 : Word).toNat = 64 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    have e : (Menu.turn.res.toState s).pc = if i+1 < n then 0x6d98 else 0x6da4 := by
      change (if (s.getReg .x6 + 64).ult (s.getReg .x7) then 0x6d98 else 0x6da4) = _
      simp only [BitVec.ult,decide_eq_true_eq,next,bound]
      split_ifs <;> first | rfl | omega
    obtain ⟨t,q,g,k⟩ := ih (i := i+1) (by omega) e next bound
    have cost := (quietThree hash r (.inr (pc.trans (if_pos (by omega))))).trans g
    have eq : 3 + 3*left = 3*(left+1) := by omega
    rw [eq] at cost
    exact ⟨_,(r.trans q).of_eq eq eq,cost,k⟩

theorem quietClear (hash : Hash) (pc : s.pc = 0x6d8c) (pos : 0 < n) (lim : n ≤ 64)
    (count : (s.getReg .x26).toNat = n) :
    ∃ t, Quiet hash s t (4+384*n) ∧ t.pc = 0x7164 ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ a, OutsideMenu a → t.getMem a = s.getMem a) ∧
      ∀ j, j < 128*n → t.getMem (Menu.flag j) = 0 := by
  obtain ⟨t,path,last,base,keep,flags⟩ := Owner.clear pc pos lim count
  have first : CodeAt image 0x6d8c Menu.setupCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have endAt : CodeAt image 0x6da4 Menu.endCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have r := symRun_sound Menu.setup first s pc True.intro
  have bound : ((Menu.setup.res.toState s).getReg .x7).toNat = 0x80000 + 64*(128*n) := by
    change ((s.getReg .x26 <<< (13 : Nat)) + 0x80000).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,count,
      show (0x80000 : Word).toNat = 0x80000 from rfl]
    omega
  obtain ⟨u,q,cost,p⟩ := quietLoop (s := Menu.setup.res.toState s) (i := 0) (n := 128*n)
    hash (128*n) (by omega) (by omega) (if_pos (by omega)).symm rfl bound
  have f := symRun_sound Menu.finish endAt u p True.intro
  have seq : Steps image s (3+3*(128*n)+1) (3+3*(128*n)+1) _ := (r.trans q).trans f
  have eq := quietEnd path (seq.of_eq (by omega) rfl)
  refine ⟨t,?_,last,base,keep,flags⟩
  rw [eq]
  exact (((quietThree hash r (.inl pc)).trans cost).trans (quietJump hash f p)).cast (by omega)

#print axioms quietClear
end Alias29.U2752.Signer.Scan.Stores.Owner.LogMenu
