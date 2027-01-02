import TopTwinsProbe

/-! Scan every older entry in order, stopping at the first complete match. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}

def slot (s : MachineState) (i : Nat) := s.getReg .x16 + BitVec.ofNat 64 (32*i)

@[simp] theorem slot_zero (s : MachineState) : slot s 0 = s.getReg .x16 := by
  simp [slot]

theorem Next.slot_succ (a : Next s t) (i : Nat) : slot s (i+1) = slot t i := by
  rw [slot, slot, a.cur, Nat.mul_succ, Nat.add_comm (32*i), ← bv_ofNat_add, ← BitVec.add_assoc]
  rfl

theorem Next.twin (a : Next s t) (i : Nat) : Twin s (slot s (i+1)) ↔ Twin t (slot t i) := by
  rw [Twin, Twin, a.slot_succ, a.mem, a.mem, a.regs .x13 (by decide), a.regs .x15 (by decide)]

def Miss (s : MachineState) (n : Nat) : Prop :=
  ∀ i, i < n → ¬ Twin s (slot s i)

theorem Next.miss (a : Next s t) (head : ¬ Twin s (s.getReg .x16)) (tail : Miss t n) :
    Miss s (n+1) := by
  intro i hi
  cases i with
  | zero => rwa [slot_zero]
  | succ j => exact fun h => tail j (by omega) ((a.twin j).mp h)

/-- The loop either leaves x26 and memory unchanged, or flags exactly
the first earlier equal value and the fresh value. -/
def Outcome (s t : MachineState) (n : Nat) : Prop :=
  (Miss s n ∧ t.getReg .x26 = s.getReg .x26 ∧ ∀ p, t.getMem p = s.getMem p) ∨
  ∃ i, i < n ∧ Miss s i ∧ Twin s (slot s i) ∧ Marked s t (slot s i)

theorem Next.outcome (a : Next s t) (head : ¬ Twin s (s.getReg .x16)) (tail : Outcome t u n) :
    Outcome s u (n+1) := by
  rcases tail with ⟨none,reg,mem⟩ | ⟨i,hi,miss,hit,mark⟩
  · exact .inl ⟨a.miss head none, reg.trans (a.regs .x26 (by decide)),
      fun p => (mem p).trans (a.mem p)⟩
  · refine .inr ⟨i+1, by omega, a.miss head miss, (a.twin i).mpr hit, ?_⟩
    rw [a.slot_succ]
    simpa only [Marked, a.mem, a.regs .x8 (by decide)] using mark

theorem Ready.scan_shared (h : Ready s n) (block : ScanAt im base) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+2 ∧ t.pc = base+44 ∧
      RegsPreserved [.x16,.x19,.x26] s t ∧ Outcome s t n := by
  induction n generalizing s with
  | zero =>
    have eq : s.getReg .x16 = s.getReg .x8 :=
      BitVec.eq_of_toNat_eq (by simpa using h.entries)
    have run := testSteps_shared block pc
    rw [if_pos eq] at run
    exact ⟨_,1,run,by decide,rfl,SymState.regsPreserved rfl s _,
      .inl ⟨fun i hi => by omega, rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨t,k,run,(⟨bound,none,p,a⟩ | ⟨cost,hit,p,regs,marked⟩)⟩ := h.step_shared block pc
    · obtain ⟨u,c,tailRun,tailCost,endPc,kept,out⟩ := ih (a.ready h) p
      exact ⟨_,_,run.trans tailRun,by omega,endPc,
        a.regs.trans kept (by simp) (by simp),a.outcome none out⟩
    · refine ⟨_,_,run,by omega,p,regs,.inr ⟨0,by omega,fun i hi => by omega,?_⟩⟩
      rw [slot_zero]
      exact ⟨hit, marked⟩

theorem Ready.scan (h : Ready s n) (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+2 ∧ t.pc = base+44 ∧
      RegsPreserved [.x16,.x19,.x26] s t ∧ Outcome s t n :=
  h.scan_shared (scanAt block) pc

end Alias29.U2752.TopTwins
