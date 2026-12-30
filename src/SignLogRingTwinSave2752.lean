import SignLogRingTwinFirst2752
import SignLogRingCopy2752

/-! Use the deterministic six-instruction commit to identify both
destination triples. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (source)

theorem at_source (r : Site d j i n s) :
    s.getReg .x20 = source (w (buffer j)) i := by
  rw [r.dst,source,w_shl,w_add,show i*2^5 = 32*i by omega]

theorem saving (h : Hash) (hp : s.pc = pc 203) (r : Site d j i n s) (hi : i < width d j) :
    Charge h s (save.res.toState s) 0 6 ∧
    (save.res.toState s).pc = (if i+1 < width d j then pc 91 else pc 209) ∧
    Site d j (i+1) n (save.res.toState s) ∧ Frame s (save.res.toState s) := by
  have room : Room (s.getReg .x20) := by
    rw [at_source r]
    exact source_ok (buffer_ok _) (lt_of_lt_of_le hi (width_max d j))
  have a := symRun_sound save (here 203 6 (by decide)) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
  obtain ⟨t,run,pt,site,frame,_⟩ := commit hp r hi
  have endAt : t = save.res.toState s := Row2.LogCharge.same_end run a
  subst t
  exact ⟨Charge.steps h run (by rw [hp];decide) (by rw [hp];decide) (by decide),pt,site,frame⟩

theorem saved (l : Site d j i n s) (r : Site d j i n t) (eq : Value s t) :
    Retain s t (save.res.toState s) (save.res.toState t) ∧
    ∀ a, Lane (source (w (buffer j)) i) a → Agree (save.res.toState s) (save.res.toState t) a := by
  have mem (x : MachineState) (a : Word) :
      (save.res.toState x).getMem a = painted x (x.getReg .x20) a := rfl
  constructor
  · intro a _ old
    unfold Agree at old ⊢
    rw [mem,mem,at_source l,at_source r,painted,painted,eq.high,eq.mid,eq.low,old]
  · intro a lane
    unfold Agree
    rw [mem,mem,at_source l,at_source r,painted,painted,eq.high,eq.mid,eq.low]
    unfold Lane at lane
    split_ifs <;> first | rfl | tauto

#print axioms at_source
#print axioms saving
#print axioms saved
end Alias29.U2752.Signer.Scan.RingRows.Twin
