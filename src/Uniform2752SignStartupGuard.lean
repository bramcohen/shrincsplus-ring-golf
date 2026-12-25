import SignStartupGuard

/-! Image-independent half of the 2,752 startup guard (checklist row 9).

Everything image-specific (the three block results, the frame and outside
facts, x2 at the top-tree return, the miss-to-attempt links) is a field of
`StartupInputs` / `AttemptLink`. No numeral here beyond those already in
`SignStartupGuard`. A later module builds `StartupInputs` for the 2,752 image. -/

namespace Alias29.Images.StartupGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option autoImplicit false

/-- Every image-dependent premise of `guard_iff`, plus the x2 fact.
`s` is the initial state, `u` the top-tree return, `t` the state after
the branch block and its frame. -/
structure StartupInputs (b : Blocks) (sk : SecretKey) (msg : Message)
    (top : MachineState → Prop) (s u t : MachineState) : Prop where
  initial : Inputs sk msg s
  pass : ∀ a : Word, (a.toNat < 80 ∨ (65536 ≤ a.toNat ∧ a.toNat < 262144) ∨
      (393216 ≤ a.toNat ∧ a.toNat < 423680) ∨ 16736256-8 ≤ a.toNat) → u.getMem a = s.getMem a
  tree : top u
  sp : t.getReg .x2 = (b.branch.toState u).getReg .x2
  frame : ∀ a : Word, (a.toNat < 4992 ∨ 5040 ≤ a.toNat) →
      (a.toNat < 65536 ∨ 262144 ≤ a.toNat) → t.getMem a = (b.branch.toState u).getMem a
  outside : ∀ (a : BitVec 256) (z : Word), (z.toNat < 4096 ∨ 4192 ≤ z.toNat) →
      (b.done t a).getMem z = t.getMem z

/-- The x2 value required at the top-tree return (Retain.Present.sp). -/
def StartupInputs.X2 (u : MachineState) : Prop := u.getReg .x2 = 0xff6000#64

/-- Guard at the return of the startup blocks, every salt answer. -/
theorem guard_at_return {b : Blocks} {sk : SecretKey} {msg : Message}
    {top : MachineState → Prop} {s u t : MachineState}
    (inp : StartupInputs b sk msg top s u t) (x2 : StartupInputs.X2 u) :
    ∀ a : BitVec 256, Guard sk msg top (b.done t a) :=
  (guard_iff (sk := sk) (msg := msg) (s := s) (u := u) (t := t) (top := top) b inp.initial
    inp.pass inp.tree inp.sp inp.frame inp.outside).2 x2

/-- One guarded answer already forces x2 at the top-tree return. -/
theorem x2_of_guard {b : Blocks} {sk : SecretKey} {msg : Message}
    {top : MachineState → Prop} {s u t : MachineState}
    (inp : StartupInputs b sk msg top s u t)
    (h : ∀ a : BitVec 256, Guard sk msg top (b.done t a)) : StartupInputs.X2 u :=
  (guard_iff (sk := sk) (msg := msg) (s := s) (u := u) (t := t) (top := top) b inp.initial
    inp.pass inp.tree inp.sp inp.frame inp.outside).1 h

/-- Link from the guarded state `g` (the loop head after the salt answer)
to the entry `t'` of the paid attempt, via the intermediate state `z`
(Caller.Same, then Caller.Signed). Image-specific facts, kept abstract. -/
structure AttemptLink (g z t' : MachineState) : Prop where
  lo : ∀ a : Word, a.toNat < 4096 → z.getMem a = g.getMem a
  hi : ∀ a : Word, 4192 ≤ a.toNat → z.getMem a = g.getMem a
  sp : z.getReg .x2 = g.getReg .x2
  sp' : t'.getReg .x2 = z.getReg .x2
  outside : ∀ a : Word, (a.toNat < 4096 ∨ (4384 ≤ a.toNat ∧ a.toNat < 5120) ∨
      5168 ≤ a.toNat) → t'.getMem a = z.getMem a

theorem guard_at_paid_attempt {sk : SecretKey} {msg : Message}
    {top : MachineState → Prop} {g z t' : MachineState}
    (h : Guard sk msg top g) (link : AttemptLink g z t') : Guard sk msg top t' :=
  Guard.at_attempt (s := g) (z := z) (t := t') h link.lo link.hi link.sp link.sp' link.outside

/-- Every paid miss (for every salt answer) carries the guard. `z`/`t'`
give the loop head and paid-attempt entry as functions of the answer. -/
theorem guard_each_miss {b : Blocks} {sk : SecretKey} {msg : Message}
    {top : MachineState → Prop} {s u t : MachineState}
    (inp : StartupInputs b sk msg top s u t) (x2 : StartupInputs.X2 u)
    (z t' : BitVec 256 → MachineState)
    (link : ∀ a : BitVec 256, AttemptLink (b.done t a) (z a) (t' a)) :
    ∀ a : BitVec 256, Guard sk msg top (t' a) :=
  fun a => guard_at_paid_attempt (guard_at_return inp x2 a) (link a)

/-- Retry handler may rewrite the mask interval: guard survives. -/
theorem guard_recover {sk : SecretKey} {msg : Message}
    {top : MachineState → Prop} {g : MachineState} (h : Guard sk msg top g) :
    ∀ z : MachineState, z.getReg .x2 = g.getReg .x2 →
      (∀ a : Word, (a.toNat < 393216 ∨ 423680 ≤ a.toNat) → z.getMem a = g.getMem a) →
      Guard sk msg top z :=
  (recover_iff (s := g) (sk := sk) (msg := msg) (top := top)).mpr h

#print axioms Alias29.Images.StartupGuard.guard_at_return
#print axioms Alias29.Images.StartupGuard.x2_of_guard
#print axioms guard_at_paid_attempt
#print axioms guard_each_miss
#print axioms guard_recover
end Alias29.Images.StartupGuard
