import SignGateCode

/-! The common schedule of digit calls in generators/pack_image_2752.py.
The program repeats one call for fields 132 down to 2. The other sites
set the width and radix before each call. -/
namespace Alias29.U2752.Signer.PackCommon
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000

private def code : List (BitVec 32) :=
  [0x06500313, 0x4da00393, 0x0e000fef, 0x06400313, 0x4d100393, 0x0d400fef,
   0x06400313, 0x4d500393, 0x0c800fef, 0x06500313, 0x4ef00393, 0x0bc00fef,
   0x03e00313, 0x0b5673b7, 0x0dd38393, 0x0ac00fef, 0x00000313, 0x00500393,
   0x0a000fef, 0x00000313, 0x00500393, 0x09400fef, 0x00000313, 0x00800393,
   0x08800fef, 0x00000313, 0x00300393, 0x07c00fef, 0x00000313, 0x00800393,
   0x07000fef, 0x07800313, 0x10600393, 0x06400fef, 0x07900313, 0x08300393,
   0x08300493, 0x05400fef, 0xfff48493, 0xfe049ce3, 0x07900313, 0x08700393,
   0x04000fef, 0x05c00313, 0x00100393, 0x03400fef]

private theorem code_at : CodeAt image 0x67fc code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

structure Site where
  offset : Nat
  count : Nat
  width : Nat
  radix : Nat
  deriving DecidableEq

/-- Offset and length in instructions, followed by the digit parameters.
The default case within the schedule is the repeated JAL. -/
def site : Nat → Site
  | 143 => ⟨0, 3, 101, 1242⟩
  | 142 => ⟨3, 3, 100, 1233⟩
  | 141 => ⟨6, 3, 100, 1237⟩
  | 140 => ⟨9, 3, 101, 1263⟩
  | 139 => ⟨12, 4, 62, 190214365⟩
  | 138 => ⟨16, 3, 0, 5⟩
  | 137 => ⟨19, 3, 0, 5⟩
  | 136 => ⟨22, 3, 0, 8⟩
  | 135 => ⟨25, 3, 0, 3⟩
  | 134 => ⟨28, 3, 0, 8⟩
  | 133 => ⟨31, 3, 120, 262⟩
  | 132 => ⟨34, 4, 121, 131⟩
  | 1 => ⟨40, 3, 121, 135⟩
  | 0 => ⟨43, 3, 92, 1⟩
  | _ => ⟨37, 1, 121, 131⟩

def word (n : Nat) := BitVec.ofNat 64 n

def Site.pc (z : Site) := 0x67fc + word (4*z.offset)
def Site.link (z : Site) := z.pc + word (4*z.count)
def Site.args (z : Site) (s : MachineState) (r : Reg) (n : Nat) :=
  if z.count = 1 then s.getReg r else word n

structure Called (z : Site) (s t : MachineState) : Prop where
  pc : t.pc = 0x68e4
  link : t.getReg .x31 = z.link
  width : t.getReg .x6 = z.args s .x6 z.width
  radix : t.getReg .x7 = z.args s .x7 z.radix
  counter : t.getReg .x9 = if z.offset = 34 then 131 else s.getReg .x9
  x1 : t.getReg .x1 = s.getReg .x1
  x2 : t.getReg .x2 = s.getReg .x2
  x3 : t.getReg .x3 = s.getReg .x3
  x4 : t.getReg .x4 = s.getReg .x4
  x5 : t.getReg .x5 = s.getReg .x5
  x8 : t.getReg .x8 = s.getReg .x8
  mem : t.mem = s.mem

private def Checked (z : Site) : Prop :=
  z.offset + z.count ≤ code.length ∧
  ∃ r, symRun {} ((code.drop z.offset).take z.count) z.pc z.count = some r ∧
    r.steps = z.count ∧ r.cycles = z.count ∧
    ∀ s, r.obligs s ∧ Called z s (r.toState s)

private theorem checked (i : Nat) (hi : i < 144) : Checked (site i) := by
  have split : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 132) ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨
      i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨
      i = 142 ∨ i = 143 := by omega
  rcases split with rfl|rfl|h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    try
      have all : ∀ j : Fin 132, 2 ≤ j.val → site j.val = site 2 := by decide +kernel
      rw [all ⟨i,h.2⟩ h.1]
  all_goals
    exact ⟨by decide, _, rfl, rfl, rfl,
      fun _ => ⟨True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem call {s : MachineState} (i : Nat) (hi : i < 144) (pc : s.pc = (site i).pc) :
    ∃ t, Steps image s (site i).count (site i).count t ∧ Called (site i) s t := by
  obtain ⟨fit,r,run,steps,cycles,out⟩ := checked i hi
  have block := CodeAt.sub code_at (site i).offset (site i).count fit
  have e := symRun_sound run block s pc (out s).1
  exact ⟨_, e.of_eq steps cycles, (out s).2⟩

def branchCode : List (BitVec 32) := [0xfff48493, 0xfe049ce3]
theorem branch_at : CodeAt image 0x6894 branchCode := CodeAt.sub code_at 38 2 (by decide)
abbrev branch.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r9 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x6890#64) (.c 0x689c#64)), .branch, 2, 2⟩
theorem branch : (symRun {} branchCode 0x6894 2) = some branch.res := by rfl

#print axioms call
end Alias29.U2752.Signer.PackCommon
