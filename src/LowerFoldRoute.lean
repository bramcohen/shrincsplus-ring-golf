import LowerFoldCode

/-! Each branch of the lower signer selector, with exact steps,
cycles and the actual endpoint index left in x21. -/
namespace Alias29.U2752.LowerFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open LeafMark.Fold (middle late decStep test)

structure Choice where
  pos : Word
  steps : Nat
  cycles : Nat

def Choice.before (n : Nat) (c : Choice) : Choice := ⟨c.pos,n + c.steps,n + c.cycles⟩

def rotating (m : Layer) (i depth : Word) : Choice :=
  let bits := variant m 0x420415320#64 0x630315420#64
  let bias := (bits >>> ((i <<< (2 : Nat)).toNat % 64)) &&& 15
  ⟨rv64_remu (depth + bias) (w (pairs m)) <<< (1 : Nat),12,15⟩

def upper (m : Layer) (p : Word) : Choice :=
  let x := p <<< (1 : Nat)
  ⟨variant m x (x + (-1#64)),2,2⟩

def delayed (m : Layer) (i z : Word) : Choice :=
  Choice.before 2 (if z >>> (63 : Nat) == 0 then rotating m i z else
    Choice.before 4 (upper m (((z+i) &&& 1) + w (pairs m))))

def bottom (m : Layer) (i z : Word) : Choice :=
  Choice.before 2 (if z == -2#64 then Choice.before 2 (upper m (w (pairs m+2)))
    else Choice.before 1 (delayed m i (z + (-1#64))))

def less (x k : Word) := (if x.ult k then 1#64 else 0#64) != 0

def later (m : Layer) (i depth : Word) : Choice :=
  let z := depth + (-2#64)
  Choice.before 3 (if less i 6 then delayed m i z else bottom m i z)

def choose (m : Layer) (digit step : Word) : Choice :=
  let i := digit + (-w (plain m))
  let depth := w (rounds m - 1) - step
  Choice.before 5 (if less i 4 then rotating m i depth else later m i depth)

def temp : List Reg := [.x20,.x21,.x22]

def Routed (m : Layer) (s : MachineState) (c : Choice) : Prop :=
  ∃ t, Steps image s c.steps c.cycles t ∧ t.pc = site m 33 ∧
    t.getReg .x21 = c.pos ∧ RegsPreserved temp s t ∧ ∀ a, t.getMem a = s.getMem a

variable {m : Layer} {s t : MachineState}

private theorem before {n : Nat} {c : Choice} (run : Steps image s n n t)
    (regs : RegsPreserved temp s t) (mem : ∀ a, t.getMem a = s.getMem a)
    (tail : Routed m t c) : Routed m s (Choice.before n c) := by
  obtain ⟨u,r,p,x,keep,frame⟩ := tail
  exact ⟨u,run.trans r,p,x,fun a ha => (keep a ha).trans (regs a ha),
    fun a => (frame a).trans (mem a)⟩

private theorem rotation (pc : s.pc = site m 19) :
    Routed m s (rotating m (s.getReg .x20) (s.getReg .x21)) := by
  cases m
  case ht1 =>
    exact ⟨_,symRun_reloc LeafMark.Fold.rotate (by decide) (rotate_at .ht1) s pc trivial,
      rfl,rfl,SymState.regsPreserved (st := LeafMark.Fold.rotate.res.st) rfl s _,fun _ => rfl⟩
  all_goals
    exact ⟨_,symRun_reloc evenRotate (by decide) (rotate_at _) s pc trivial,rfl,rfl,
      SymState.regsPreserved (st := evenRotate.res.st) rfl s _,fun _ => rfl⟩

private theorem upper_run (pc : s.pc = site m 31) :
    Routed m s (upper m (s.getReg .x21)) := by
  cases m
  case ht1 =>
    exact ⟨_,symRun_reloc LeafMark.Fold.shift (by decide) (shift_at .ht1) s pc trivial,
      rfl,rfl,SymState.regsPreserved (st := LeafMark.Fold.shift.res.st) rfl s _,fun _ => rfl⟩
  all_goals
    exact ⟨_,symRun_reloc evenShift (by decide) (shift_at _) s pc trivial,rfl,rfl,
      SymState.regsPreserved (st := evenShift.res.st) rfl s _,fun _ => rfl⟩

private theorem flip_run (pc : s.pc = site m 13) :
    Routed m s (Choice.before 4 (upper m (((s.getReg .x21 + s.getReg .x20) &&& 1) + w (pairs m)))) := by
  cases m
  case ht1 =>
    exact before (symRun_reloc LeafMark.Fold.flip (by decide) (flip_at .ht1) s pc trivial)
      (SymState.regsPreserved (st := LeafMark.Fold.flip.res.st) rfl s _) (fun _ => rfl)
      (upper_run rfl)
  all_goals
    exact before (symRun_reloc evenFlip (by decide) (flip_at _) s pc trivial)
      (SymState.regsPreserved (st := evenFlip.res.st) rfl s _) (fun _ => rfl) (upper_run rfl)

private theorem last_run (pc : s.pc = site m 17) :
    Routed m s (Choice.before 2 (upper m (w (pairs m+2)))) := by
  cases m
  case ht1 =>
    exact before (symRun_reloc LeafMark.Fold.finalPair (by decide) (last_at .ht1) s pc trivial)
      (SymState.regsPreserved (st := LeafMark.Fold.finalPair.res.st) rfl s _) (fun _ => rfl)
      (upper_run rfl)
  all_goals
    exact before (symRun_reloc evenLast (by decide) (last_at _) s pc trivial)
      (SymState.regsPreserved (st := evenLast.res.st) rfl s _) (fun _ => rfl) (upper_run rfl)

private theorem delayed_run (pc : s.pc = site m 11) :
    Routed m s (delayed m (s.getReg .x20) (s.getReg .x21)) := by
  let t := test.res.st.toState s (test.res.pc.eval s + (site m 11 - 0x1000#64))
  have next : t.pc = (if s.getReg .x21 >>> (63 : Nat) == 0 then 4128#64 else 4104#64) +
      (site m 11 - 0x1000#64) := rfl
  apply before (symRun_reloc test (by decide) (test_at m) s pc (by trivial))
    (SymState.regsPreserved (st := test.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact rotation (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact flip_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

private theorem reduce_run (pc : s.pc = site m 10) :
    Routed m s (Choice.before 1 (delayed m (s.getReg .x20) (s.getReg .x21 + (-1#64)))) := by
  let t := decStep.res.st.toState s (decStep.res.pc.eval s + (site m 10 - 0x1000#64))
  exact before (symRun_reloc decStep (by decide) (dec_at m) s pc (by trivial))
    (SymState.regsPreserved (st := decStep.res.st) (by decide) s _) (fun _ => rfl)
    (delayed_run (m := m) (s := t) (by cases m <;> rfl))

private theorem bottom_run (pc : s.pc = site m 8) :
    Routed m s (bottom m (s.getReg .x20) (s.getReg .x21)) := by
  let t := late.res.st.toState s (late.res.pc.eval s + (site m 8 - 0x1000#64))
  have next : t.pc = (if s.getReg .x21 == -2#64 then 4132#64 else 4104#64) +
      (site m 8 - 0x1000#64) := rfl
  apply before (symRun_reloc late (by decide) (late_at m) s pc (by trivial))
    (SymState.regsPreserved (st := late.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact last_run (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact reduce_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

private theorem later_run (pc : s.pc = site m 5) :
    Routed m s (later m (s.getReg .x20) (s.getReg .x21)) := by
  let t := middle.res.st.toState s (middle.res.pc.eval s + (site m 5 - 0x1000#64))
  have next : t.pc = (if less (s.getReg .x20) 6 then 4120#64 else 4108#64) +
      (site m 5 - 0x1000#64) := rfl
  apply before (symRun_reloc middle (by decide) (middle_at m) s pc (by trivial))
    (SymState.regsPreserved (st := middle.res.st) (by decide) s _) (fun _ => rfl)
  split
  · rename_i eq
    exact delayed_run (s := t) (m := m) (by rw [next, if_pos eq]; cases m <;> rfl)
  · rename_i ne
    exact bottom_run (s := t) (m := m) (by rw [next, if_neg ne]; cases m <;> rfl)

theorem route (pc : s.pc = start m) :
    Routed m s (choose m (s.getReg .x9) (s.getReg .x29)) := by
  let block := variant m evenEarly.res LeafMark.Fold.early.res
  let t := block.st.toState s (block.pc.eval s + (site m 0 - 0x1000#64))
  have hp : s.pc = site m 0 := by rw [pc]; cases m <;> rfl
  have step : Steps image s 5 5 t := by
    cases m
    case ht1 => exact symRun_reloc LeafMark.Fold.early (by decide) (first_at .ht1) s hp trivial
    all_goals exact symRun_reloc evenEarly (by decide) (first_at _) s hp trivial
  have next : t.pc = (if less (s.getReg .x9 + (-w (plain m))) 4 then 4172#64 else 4116#64) +
      (site m 0 - 0x1000#64) := by cases m <;> rfl
  apply before step (SymState.regsPreserved (st := block.st) (by cases m <;> rfl) s _)
    (fun _ => by cases m <;> rfl)
  split
  · rename_i eq
    have h := rotation (s := t) (m := m) (by rw [next,if_pos eq]; cases m <;> rfl)
    cases m <;> exact h
  · rename_i ne
    have h := later_run (s := t) (m := m) (by rw [next,if_neg ne]; cases m <;> rfl)
    cases m <;> exact h

end Alias29.U2752.LowerFold
