import SignLogRingColumns2752

/-! Charge rows by width and degree. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

variable {s t : MachineState} {d j n : ℕ}

def allowance (k b : ℕ) := k*(37+33*2049) + 37*b

theorem one_row {w n a : ℕ} (cap : w ≤ 2049) (init : a ≤ 28) :
    a + w*(70+37*n) + 9 ≤ allowance 1 (w*(1+n)) := by
  unfold allowance
  rw [Nat.mul_add w 70,Nat.mul_add w 1,Nat.mul_one,Nat.mul_left_comm w 37]
  omega

theorem row (h : Hash) (hp : s.pc = pc 63) (hj : j < 45) (r : Start d (j+1) s) :
    let b := width d (j+1) * (1+degree s (j+1))
    ∃ t, Charge h s t b (allowance 1 b) ∧
      t.pc = (if 2 ≤ j then pc 63 else pc 218) ∧ Start d j t ∧ Frame s t := by
  intro b
  obtain ⟨u,k,a,bound,pu,ru,mem⟩ := setup hp r (by omega)
  obtain ⟨v,body,pv,rv,f⟩ := columns h (by omega) ru
    (pu.trans (if_pos (width_pos _ _)).symm) (width d (j+1)) (Nat.zero_add _)
  obtain ⟨t,c,pt,rt,out⟩ := finish pv hj rv
  have g : Frame s u := fun _ _ => by rw [MachineState.getMem,mem]; rfl
  have q : Frame v t := fun _ _ => by rw [MachineState.getMem,out]; rfl
  have first := Charge.steps h a (by rw [hp]; decide) (by rw [hp]; decide) (by omega)
  have last := Charge.steps h c (by rw [pv]; decide) (by rw [pv]; decide) (by decide)
  have run := (first.trans body).trans last
  rw [Nat.zero_add,Nat.add_zero] at run
  exact ⟨t,run.weaken (one_row (width_max _ _) bound),pt,rt,(g.trans f).trans q⟩

theorem descend (h : Hash) (k : Nat) (hk : k ≤ 44) (r : Start d (k+1) s)
    (hp : s.pc = if 2 ≤ k+1 then pc 63 else pc 218) :
    ∃ t, Charge h s t (blocks s d k) (allowance k (blocks s d k)) ∧
      t.pc = pc 218 ∧ Start d 1 t ∧ Frame s t := by
  induction k generalizing s with
  | zero =>
    rw [if_neg (by decide)] at hp
    have idRun : Charge h s s 0 0 :=
      ⟨fun _ ok => .next ok,0,Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix.refl,le_rfl⟩
    exact ⟨s,idRun,hp,r,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,a,pu,ru,f⟩ := row h (hp.trans (if_pos (by omega))) (by omega) r
    obtain ⟨t,b,pt,rt,g⟩ := ih (by omega) ru pu
    rw [f.blocks_eq k (by omega)] at b
    rw [blocks]
    refine ⟨t,(a.trans b).weaken ?_,pt,rt,f.trans g⟩
    unfold allowance
    rw [show k + 1 + 1 = k + 2 from rfl]
    omega

#print axioms one_row
#print axioms row
#print axioms descend
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
