import SignLogRingSetup2752

/-! Bound one column and sum the actual number of columns in a row. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge window)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

variable {d j i n : Nat}

theorem column (h : Hash) (hp : s.pc = pc 91) (r : Site d j i n s)
    (hj : j ≤ 45) (hi : i < width d j) :
    ∃ t, Charge h s t (1+n) (70+37*n) ∧ t.pc = (if i+1 < width d j then pc 91 else pc 209) ∧
      Site d j (i+1) n t ∧ Frame s t := by
  have sm : i < 2049 := lt_of_lt_of_le hi (width_max d j)
  have src : Buffer (s.getReg .x19) := by rw [r.src]; exact buffer_ok _
  have ok : Room (s.getReg .x30) := by
    rw [r.path]
    simp only [Room,slot,w,BitVec.toNat_ofNat]
    omega
  have start : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 =
      w (i*2^14 + (j*2^26 + 256)) := by rw [r.index,r.base,factor,w_shl,w_add]
  obtain ⟨u,a,pu,f⟩ := body h hp r.port r.limit src ok sm r.index start
    (n:=n) (by have := r.bound; omega) r.choice
  obtain ⟨t,b,pt,g,mem,_⟩ := commit pu (r.keep f) hi
  have endRun := Charge.steps h b (by rw [pu]; decide) (by rw [pu]; decide) (by decide)
  exact ⟨t,(a.trans endRun).weaken (by omega),pt,g,f.mem.trans mem⟩

theorem columns (h : Hash) (hj : j ≤ 45) (r : Site d j i n s)
    (hp : s.pc = if i < width d j then pc 91 else pc 209) (k : Nat)
    (endAt : i+k = width d j) :
    ∃ t, Charge h s t (k*(1+n)) (k*(70+37*n)) ∧ t.pc = pc 209 ∧ Site d j (width d j) n t ∧ Frame s t := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst i
    rw [if_neg (by omega)] at hp
    simp only [Nat.zero_mul]
    have idRun : Charge h s s 0 0 :=
      ⟨fun _ ok => .next ok,0,Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix.refl,le_rfl⟩
    exact ⟨_,idRun,hp,r,fun _ _ => rfl⟩
  | succ k ih =>
    have lt : i < width d j := by omega
    obtain ⟨u,a,pu,f,mem⟩ := column h (hp.trans (if_pos lt)) r hj lt
    obtain ⟨t,b,pt,g,out⟩ := ih f pu (by omega)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (k*(1+n)),Nat.add_comm (k*(70+37*n))]
    exact ⟨_,a.trans b,pt,g,mem.trans out⟩

#print axioms column
#print axioms columns
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
