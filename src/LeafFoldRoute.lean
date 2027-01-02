import LeafFoldCode

/-! Follow each branch of the HT3 selector. The result contains the
left endpoint index and the two exact costs before the pair loads. -/

namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

structure Choice where
  pos : Word
  steps : Nat
  cycles : Nat

def Choice.before (n : Nat) (c : Choice) : Choice := ⟨c.pos, n + c.steps, n + c.cycles⟩

def rotating (i depth : Word) : Choice :=
  let bias := (0x630315420#64 >>> ((i <<< (2 : Nat)).toNat % 64)) &&& 15
  ⟨rv64_remu (depth + bias) 7 <<< (1 : Nat), 12, 15⟩

def upper (p : Word) : Choice := ⟨(p <<< (1 : Nat)) + (-1#64), 2, 2⟩

def delayed (i z : Word) : Choice :=
  Choice.before 2 (if z >>> (63 : Nat) == 0 then rotating i z else
    Choice.before 4 (upper (((z+i) &&& 1) + 7)))

def bottom (i z : Word) : Choice :=
  Choice.before 2 (if z == -2#64 then Choice.before 2 (upper 9)
    else Choice.before 1 (delayed i (z + (-1#64))))

def less (x k : Word) := (if x.ult k then 1#64 else 0#64) != 0

def later (i depth : Word) : Choice :=
  let z := depth + (-2#64)
  Choice.before 3 (if less i 6 then delayed i z else bottom i z)

def choose (digit step : Word) : Choice :=
  let i := digit + (-13#64)
  let depth := 41#64 - step
  Choice.before 5 (if less i 4 then rotating i depth else later i depth)

def temp : List Reg := [.x20,.x21,.x22]

def Routed (m : Mode) (s : MachineState) (c : Choice) : Prop :=
  ∃ t, Steps m.image s c.steps c.cycles t ∧ t.pc = site m 144 ∧
    t.getReg .x21 = c.pos ∧ RegsPreserved temp s t ∧ ∀ a, t.getMem a = s.getMem a

variable {m : Mode} {s t : MachineState}

private theorem before {n : Nat} {c : Choice} (run : Steps m.image s n n t)
    (regs : RegsPreserved temp s t) (mem : ∀ a, t.getMem a = s.getMem a)
    (tail : Routed m t c) : Routed m s (Choice.before n c) := by
  obtain ⟨u, r, p, x, keep, frame⟩ := tail
  exact ⟨u, run.trans r, p, x, fun a ha => (keep a ha).trans (regs a ha),
    fun a => (frame a).trans (mem a)⟩

private theorem rotation (pc : s.pc = site m 88) :
    Routed m s (rotating (s.getReg .x20) (s.getReg .x21)) := by
  exact ⟨_, symRun_reloc rotate (by decide) (rotate_at m) s pc (by trivial),
    by cases m <;> rfl, rfl,
    SymState.regsPreserved (st := rotate.res.st) (by decide) s _, fun _ => rfl⟩

private theorem upper_run (pc : s.pc = site m 136) :
    Routed m s (upper (s.getReg .x21)) := by
  exact ⟨_, symRun_reloc shift (by decide) (shift_at m) s pc (by trivial),
    by cases m <;> rfl, rfl,
    SymState.regsPreserved (st := shift.res.st) (by decide) s _, fun _ => rfl⟩

private theorem flip_run (pc : s.pc = site m 64) :
    Routed m s (Choice.before 4 (upper (((s.getReg .x21 + s.getReg .x20) &&& 1) + 7))) := by
  let t := flip.res.st.toState s (flip.res.pc.eval s + (site m 64 - 0x1000#64))
  exact before (symRun_reloc flip (by decide) (flip_at m) s pc (by trivial))
    (SymState.regsPreserved (st := flip.res.st) (by decide) s _) (fun _ => rfl)
    (upper_run (m := m) (s := t) (by cases m <;> rfl))

private theorem last_run (pc : s.pc = site m 80) :
    Routed m s (Choice.before 2 (upper 9)) := by
  let t := finalPair.res.st.toState s (finalPair.res.pc.eval s + (site m 80 - 0x1000#64))
  exact before (symRun_reloc finalPair (by decide) (last_at m) s pc (by trivial))
    (SymState.regsPreserved (st := finalPair.res.st) (by decide) s _) (fun _ => rfl)
    (upper_run (m := m) (s := t) (by cases m <;> rfl))

private theorem delayed_run (pc : s.pc = site m 56) :
    Routed m s (delayed (s.getReg .x20) (s.getReg .x21)) := by
  let t := test.res.st.toState s (test.res.pc.eval s + (site m 56 - 0x1000#64))
  have next : t.pc = (if s.getReg .x21 >>> (63 : Nat) == 0 then 4128#64 else 4104#64) +
      (site m 56 - 0x1000#64) := rfl
  apply before (symRun_reloc test (by decide) (test_at m) s pc (by trivial))
    (SymState.regsPreserved (st := test.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact rotation (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact flip_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

private theorem reduce_run (pc : s.pc = site m 52) :
    Routed m s (Choice.before 1 (delayed (s.getReg .x20) (s.getReg .x21 + (-1#64)))) := by
  let t := decStep.res.st.toState s (decStep.res.pc.eval s + (site m 52 - 0x1000#64))
  exact before (symRun_reloc decStep (by decide) (dec_at m) s pc (by trivial))
    (SymState.regsPreserved (st := decStep.res.st) (by decide) s _) (fun _ => rfl)
    (delayed_run (m := m) (s := t) (by cases m <;> rfl))

private theorem bottom_run (pc : s.pc = site m 44) :
    Routed m s (bottom (s.getReg .x20) (s.getReg .x21)) := by
  let t := late.res.st.toState s (late.res.pc.eval s + (site m 44 - 0x1000#64))
  have next : t.pc = (if s.getReg .x21 == -2#64 then 4132#64 else 4104#64) +
      (site m 44 - 0x1000#64) := rfl
  apply before (symRun_reloc late (by decide) (late_at m) s pc (by trivial))
    (SymState.regsPreserved (st := late.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact last_run (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact reduce_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

private theorem later_run (pc : s.pc = site m 32) :
    Routed m s (later (s.getReg .x20) (s.getReg .x21)) := by
  let t := middle.res.st.toState s (middle.res.pc.eval s + (site m 32 - 0x1000#64))
  have next : t.pc = (if less (s.getReg .x20) 6 then 4120#64 else 4108#64) +
      (site m 32 - 0x1000#64) := rfl
  apply before (symRun_reloc middle (by decide) (middle_at m) s pc (by trivial))
    (SymState.regsPreserved (st := middle.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact delayed_run (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact bottom_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

theorem route (pc : s.pc = site m 12) :
    Routed m s (choose (s.getReg .x9) (s.getReg .x29)) := by
  let t := early.res.st.toState s (early.res.pc.eval s + (site m 12 - 0x1000#64))
  have next : t.pc = (if less (s.getReg .x9 + (-13#64)) 4 then 4172#64 else 4116#64) +
      (site m 12 - 0x1000#64) := rfl
  apply before (symRun_reloc early (by decide) (first_at m) s pc (by trivial))
    (SymState.regsPreserved (st := early.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact rotation (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact later_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

end Alias29.U2752.LeafMark.Fold
