import Uniform2752SignStartupGuard
import Alias29RetainFull

/-! Inputs of the 2,752 startup guard, as two structures to inhabit.

`BlockResults` holds the statements about the b10/b49/b70 block results
(branch, before, after) that `Blocks` and `StartupInputs.outside` need.
`X2Layout` holds x2 at the top-tree return. `FrameFacts` holds the remaining
non-block premises of `StartupInputs`. No image numeral is evaluated. -/

namespace Alias29.Images.StartupGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option autoImplicit false

/-- Addresses outside the salt window `[4096, 4192)`. -/
def OutsideSalt (z : Word) : Prop := z.toNat < 4096 ∨ 4192 ≤ z.toNat

/-- Statements about the symbolic results of b10 (`branch`), b49 (`before`)
and b70 (`after`). `Reach` is the set of states `t` at which the blocks run. -/
structure BlockResults (Reach : MachineState → Prop) (b10 b49 b70 : Result) : Prop where
  branchSP : b10.st.regs.r2 = .reg .x2
  branchMem : b10.st.mem = []
  beforeSP : b49.st.regs.r2 = .reg .x2
  afterSP : b70.st.regs.r2 = .reg .x2
  /-- b49 writes only inside the salt window. -/
  before_frame : ∀ t : MachineState, Reach t → ∀ z : Word, OutsideSalt z →
    (b49.toState t).getMem z = t.getMem z
  /-- The salt answer is written only inside the salt window. -/
  hash_frame : ∀ (t : MachineState) (a : BitVec 256), Reach t → ∀ z : Word, OutsideSalt z →
    (_root_.ShrincsGolf.Riscv.writeHash (b49.toState t) a).getMem z = (b49.toState t).getMem z
  /-- b70 writes only inside the salt window. -/
  after_frame : ∀ (t : MachineState) (a : BitVec 256), Reach t → ∀ z : Word, OutsideSalt z →
    (b70.toState (_root_.ShrincsGolf.Riscv.writeHash (b49.toState t) a)).getMem z =
      (_root_.ShrincsGolf.Riscv.writeHash (b49.toState t) a).getMem z

/-- The `Blocks` of the 2,752 image, from its block results. -/
def blocks2752 {Reach : MachineState → Prop} {b10 b49 b70 : _root_.ShrincsGolfCandidate.M167_2832.Machine.Rv.Result}
    (h : BlockResults Reach b10 b49 b70) : Blocks where
  branch := b10
  before := b49
  after := b70
  branchSP := h.branchSP
  branchMem := h.branchMem
  beforeSP := h.beforeSP
  afterSP := h.afterSP

/-- x2 at the top-tree return `u` (the 2,752 layout). -/
structure X2Layout (u : MachineState) : Prop where
  sp : u.getReg .x2 = 16736256#64

theorem X2Layout.x2 {u : MachineState} (h : X2Layout u) : StartupInputs.X2 u := by
  unfold StartupInputs.X2
  rw [h.sp]
  decide

/-- The retained plan's `Present` gives the x2 layout fact. -/
theorem X2Layout.of_present {p : Alias29.Images.Tree.Retain.Top} {u : MachineState}
    (h : Alias29.Images.Tree.Retain.Present p u) : X2Layout u :=
  ⟨h.sp⟩

/-- Non-block premises of `StartupInputs` (loader, pass, tree, branch frame). -/
structure FrameFacts (b10 : Result) (sk : SecretKey) (msg : Message)
    (top : MachineState → Prop) (Reach : MachineState → Prop) (s u t : MachineState) : Prop where
  initial : Inputs sk msg s
  pass : ∀ a : Word, (a.toNat < 80 ∨ (65536 ≤ a.toNat ∧ a.toNat < 262144) ∨
      (393216 ≤ a.toNat ∧ a.toNat < 423680) ∨ 16736256-8 ≤ a.toNat) → u.getMem a = s.getMem a
  tree : top u
  reach : Reach t
  sp : t.getReg .x2 = (b10.toState u).getReg .x2
  frame : ∀ a : Word, (a.toNat < 4992 ∨ 5040 ≤ a.toNat) →
      (a.toNat < 65536 ∨ 262144 ≤ a.toNat) → t.getMem a = (b10.toState u).getMem a

/-- The guard's image premises follow from the block results and the frame facts. -/
theorem startupInputs_of {Reach : MachineState → Prop} {b10 b49 b70 : Result}
    {sk : SecretKey} {msg : Message} {top : MachineState → Prop} {s u t : MachineState}
    (h : BlockResults Reach b10 b49 b70) (f : FrameFacts b10 sk msg top Reach s u t) :
    StartupInputs (blocks2752 h) sk msg top s u t where
  initial := f.initial
  pass := f.pass
  tree := f.tree
  sp := f.sp
  frame := f.frame
  outside := fun a z hz => by
    show (b70.toState (writeHash (b49.toState t) a)).getMem z = t.getMem z
    rw [h.after_frame t a f.reach z hz, h.hash_frame t a f.reach z hz,
      h.before_frame t f.reach z hz]

/-- Guard at the return of the startup blocks from the structures alone. -/
theorem guard_at_return_of {Reach : MachineState → Prop} {b10 b49 b70 : Result}
    {sk : SecretKey} {msg : Message} {top : MachineState → Prop} {s u t : MachineState}
    (h : BlockResults Reach b10 b49 b70) (f : FrameFacts b10 sk msg top Reach s u t)
    (x : X2Layout u) :
    ∀ a : BitVec 256, Guard sk msg top ((blocks2752 h).done t a) :=
  guard_at_return (startupInputs_of h f) x.x2

/-- Conversely, the guard forces the x2 layout fact. -/
theorem x2Layout_of_guard {Reach : MachineState → Prop} {b10 b49 b70 : Result}
    {sk : SecretKey} {msg : Message} {top : MachineState → Prop} {s u t : MachineState}
    (h : BlockResults Reach b10 b49 b70) (f : FrameFacts b10 sk msg top Reach s u t)
    (g : ∀ a : BitVec 256, Guard sk msg top ((blocks2752 h).done t a)) :
    StartupInputs.X2 u :=
  x2_of_guard (startupInputs_of h f) g

#print axioms Alias29.Images.StartupGuard.startupInputs_of
#print axioms Alias29.Images.StartupGuard.guard_at_return_of
#print axioms Alias29.Images.StartupGuard.X2Layout.x2
#print axioms Alias29.Images.StartupGuard.x2Layout_of_guard
end Alias29.Images.StartupGuard
