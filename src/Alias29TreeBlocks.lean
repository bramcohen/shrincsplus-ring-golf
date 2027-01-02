import Alias29TreeCommon
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 4400
set_option maxHeartbeats 135000

def pos (m : Mode) (j : Nat) := m.base + BitVec.ofNat 64 (4*j)
variable {m : Mode} {s : MachineState}
def segment (i j : Nat) := window Sections.CODE_ht_tree i j

theorem straight {i n fuel : Nat} {cfg : Config} {r : Result}
    (hr : symRun cfg (segment i n) 4096#64 fuel = some r)
    (hc : allPcIndep (segment i n) = true) (hn : i+n ≤ 87)
    (hp : s.pc = pos m i) (ho : r.obligs s)
    {d : Nat} (he : BitVec.ofNat 64 (4*i) + (r.pc.eval s - 4096#64) = BitVec.ofNat 64 (4*d)) :
    Steps m.image s r.steps r.cycles (r.st.toState s (pos m d)) := by
  have g := symRun_reloc hr hc (CodeAt_sub (code m) i n hn) s hp ho
  rw [bv_reloc_off _ _ _ _ he] at g
  exact g

def callSite (m : Mode) (i : Nat) (dst : Word) (s : MachineState) :=
  (s.setReg .x1 (pos m (i+1))).setPC dst
abbrev b0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffff90#64)), r8 := (.reg .x10), r9 := (.reg .x11), r18 := (.reg .x12), r19 := (.reg .x13), r20 := (.reg .x14), r21 := (.reg .x15), r22 := (.c 0#64) }, [(⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩, (.reg .x16)), (⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩, (.reg .x25)), (⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩, (.reg .x24)), (⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩, (.reg .x23)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩, (.reg .x8)), (⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩ 8]⟩, (.c 0x1050#64), .endOfCode, 20, 20⟩
theorem b0 : (symRun {noAlias:=true} (segment 0 20) 4096#64 24) = some b0.res := by rfl
abbrev b20.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x22) (.c 12#64))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (.c 12#64) }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x1034#64) (.c 0x100c#64)), .branch, 3, 6⟩
theorem b20 : (symRun {noAlias:=true} (segment 20 3) 4096#64 24) = some b20.res := by rfl
abbrev b23.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .divu (.reg .x19) (.reg .x6))
  let e1 : E := (.bin .divu (.reg .x22) (.reg .x6))
  ⟨⟨{ RegFile.init with r5 := e0, r12 := e1, r23 := (.c 0x6000#64) }, [], []⟩, (.ite .eq e1 e0 (.c 0x1028#64) (.c 0x1010#64)), .branch, 4, 10⟩
theorem b23 : (symRun {noAlias:=true} (segment 23 4) 4096#64 24) = some b23.res := by rfl
abbrev b27.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x23) (.c 0xfffffffffffffc00#64))
  ⟨⟨{ RegFile.init with r10 := (.reg .x8), r11 := (.reg .x9), r13 := (.ld (.bin .add (.reg .x21) (.c 8#64))), r14 := e0, r23 := e0 }, [], [.valid ⟨(some (.reg .x21)), 8#64⟩ 8]⟩, (.c 0x1014#64), .endOfCode, 5, 5⟩
theorem b27 : (symRun {noAlias:=true} (segment 27 5) 4096#64 24) = some b27.res := by rfl
abbrev b33.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x22) (.reg .x19) (.c 0x101c#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem b33 : (symRun {noAlias:=true} (segment 33 1) 4096#64 24) = some b33.res := by rfl
abbrev b40.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.c 0#64) }, [], []⟩, (.ite .ne (.reg .x22) (.reg .x20) (.c 0x100c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem b40 : (symRun {noAlias:=true} (segment 40 2) 4096#64 24) = some b40.res := by rfl
abbrev b43.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x8), r11 := (.reg .x9), r12 := (.reg .x22), r14 := (.ld (.bin .add (.reg .x21) (.c 24#64))), r15 := (.bin .add (.ld (.bin .add (.reg .x21) (.c 32#64))) (.c 0xffffffffffffffff#64)), r16 := (.reg .x23) }, [], [.valid ⟨(some (.reg .x21)), 32#64⟩ 8, .valid ⟨(some (.reg .x21)), 24#64⟩ 8]⟩, (.c 0x101c#64), .endOfCode, 7, 7⟩
theorem b43 : (symRun {noAlias:=true} (segment 43 7) 4096#64 24) = some b43.res := by rfl
abbrev b51.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x22), r11 := (.ld (.bin .add (.reg .x21) (.c 104#64))), r13 := (.reg .x10), r14 := (.reg .x11), r15 := (.reg .x12) }, [], [.valid ⟨(some (.reg .x21)), 104#64⟩ 8]⟩, (.c 0x1014#64), .endOfCode, 5, 5⟩
theorem b51 : (symRun {noAlias:=true} (segment 51 5) 4096#64 24) = some b51.res := by rfl
abbrev b57.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x21) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.ld (.reg .x21))
  let e3 : E := (.bin .sub e2 (.reg .x11))
  let e4 : E := (.bin .sll (.c 1#64) e3)
  let e5 : E := (.bin .add (.reg .x22) (.c 1#64))
  let e6 : E := (.bin .add e4 (.reg .x10))
  let e7 : E := (.bin .sll e6 (.c 5#64))
  let e8 : E := (.bin .add (.reg .x18) e7)
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e4, r22 := e5 }, [(⟨(some e8), 16#64⟩, (.reg .x15)), (⟨(some e8), 8#64⟩, (.reg .x14)), (⟨(some e8), 0#64⟩, (.reg .x13))], [.ne ⟨(some (.reg .x21)), 8#64⟩ ⟨(some e8), 0#64⟩, .ne ⟨(some (.reg .x21)), 8#64⟩ ⟨(some e8), 8#64⟩, .ne ⟨(some (.reg .x21)), 8#64⟩ ⟨(some e8), 16#64⟩, .valid ⟨(some (.reg .x21)), 8#64⟩ 8, .valid ⟨(some e8), 16#64⟩ 8, .valid ⟨(some e8), 8#64⟩ 8, .valid ⟨(some e8), 0#64⟩ 8, .valid ⟨(some (.reg .x21)), 0#64⟩ 8]⟩, (.ite .ltu e5 e1 (.c 0xf6c#64) (.c 0x1034#64)), .branch, 13, 13⟩
theorem b57 : (symRun {noAlias:=true} (segment 57 13) 4096#64 24) = some b57.res := by rfl
abbrev b70.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.ld (.bin .add (.reg .x2) (.c 96#64))), r11 := (.reg .x18), r12 := (.reg .x9) }, [], [.valid ⟨(some (.reg .x2)), 96#64⟩ 8]⟩, (.c 0x100c#64), .endOfCode, 3, 3⟩
theorem b70 : (symRun {noAlias:=true} (segment 70 3) 4096#64 24) = some b70.res := by rfl
abbrev b74.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (.reg .x2)), r2 := (.bin .add (.reg .x2) (.c 112#64)), r8 := (.ld (.bin .add (.reg .x2) (.c 8#64))), r9 := (.ld (.bin .add (.reg .x2) (.c 16#64))), r18 := (.ld (.bin .add (.reg .x2) (.c 24#64))), r19 := (.ld (.bin .add (.reg .x2) (.c 32#64))), r20 := (.ld (.bin .add (.reg .x2) (.c 40#64))), r21 := (.ld (.bin .add (.reg .x2) (.c 48#64))), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))), r23 := (.ld (.bin .add (.reg .x2) (.c 64#64))), r24 := (.ld (.bin .add (.reg .x2) (.c 72#64))), r25 := (.ld (.bin .add (.reg .x2) (.c 80#64))) }, [], [.valid ⟨(some (.reg .x2)), 80#64⟩ 8, .valid ⟨(some (.reg .x2)), 72#64⟩ 8, .valid ⟨(some (.reg .x2)), 64#64⟩ 8, .valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 48#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8, .valid ⟨(some (.reg .x2)), 32#64⟩ 8, .valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8, .valid ⟨(some (.reg .x2)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x1030#64), .endOfCode, 12, 12⟩
theorem b74 : (symRun {noAlias:=true} (segment 74 12) 4096#64 24) = some b74.res := by rfl

def Mode.coefs : Mode → Word | .key => Keygen.PC_CODE_coefs | .sign => Sign.PC_CODE_coefs
theorem jump32 (hp : s.pc = pos m 32) :
    Steps m.image s 1 1 (callSite m 32 m.coefs s) := by
  have hf : fetch m.image s = some (.base (.JAL .x1 2096156#21)) :=
    (CodeAt.fetch_at (code m) 32 3252678895#32 rfl s hp).trans rfl
  have g := Steps.of_jal_ra hf
  rw [hp,show pos m 32 + 4#64 = pos m (32+1) by cases m <;> rfl,
      show pos m 32 + signExtend21 2096156#21 = m.coefs by cases m <;> rfl] at g
  exact g

def Mode.ht_leaf : Mode → Word | .key => Keygen.PC_CODE_ht_leaf | .sign => Sign.PC_CODE_SG_ht_leaf
theorem jump50 (hp : s.pc = pos m 50) :
    Steps m.image s 1 1 (callSite m 50 m.ht_leaf s) := by
  have hf : fetch m.image s = some (.base (.JAL .x1 2096516#21)) :=
    (CodeAt.fetch_at (code m) 50 3630166255#32 rfl s hp).trans rfl
  have g := Steps.of_jal_ra hf
  rw [hp,show pos m 50 + 4#64 = pos m (50+1) by cases m <;> rfl,
      show pos m 50 + signExtend21 2096516#21 = m.ht_leaf by cases m <;> rfl] at g
  exact g

def Mode.leaf_pos : Mode → Word | .key => Keygen.PC_CODE_leaf_pos | .sign => Sign.PC_CODE_leaf_pos
theorem jump56 (hp : s.pc = pos m 56) :
    Steps m.image s 1 1 (callSite m 56 m.leaf_pos s) := by
  have hf : fetch m.image s = some (.base (.JAL .x1 2096464#21)) :=
    (CodeAt.fetch_at (code m) 56 3575640303#32 rfl s hp).trans rfl
  have g := Steps.of_jal_ra hf
  rw [hp,show pos m 56 + 4#64 = pos m (56+1) by cases m <;> rfl,
      show pos m 56 + signExtend21 2096464#21 = m.leaf_pos by cases m <;> rfl] at g
  exact g

def Mode.ms_search : Mode → Word | .key => Keygen.PC_CODE_ms_search | .sign => Sign.PC_CODE_ms_search
theorem jump73 (hp : s.pc = pos m 73) :
    Steps m.image s 1 1 (callSite m 73 m.ms_search s) := by
  have hf : fetch m.image s = some (.base (.JAL .x1 2092824#21)) :=
    (CodeAt.fetch_at (code m) 73 4053786863#32 rfl s hp).trans rfl
  have g := Steps.of_jal_ra hf
  rw [hp,show pos m 73 + 4#64 = pos m (73+1) by cases m <;> rfl,
      show pos m 73 + signExtend21 2092824#21 = m.ms_search by cases m <;> rfl] at g
  exact g
theorem leafPosAt (m : Mode) : CodeAt m.image m.leaf_pos (unpack 32 7 Sections.CODE_leaf_pos) := by
  cases m
  · exact Sections.keygen_CODE_leaf_pos_at
  · exact Sections.sign_CODE_leaf_pos_at
abbrev lp.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x10) (.reg .x11))
  let e1 : E := (.bin .add e0 (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r5 := e1, r10 := (.bin .sub (.reg .x10) (.bin .and (.bin .srl (.reg .x11) (.c 1#64)) e1)), r11 := (.bin .sub (.c 0#64) e1) }, [], []⟩, (.c 0x1018#64), .endOfCode, 6, 6⟩
theorem lp : (symRun {} ((unpack 32 7 Sections.CODE_leaf_pos).take 6) 4096#64 10) = some lp.res := by rfl
#print axioms jump73
end Alias29.Images.Tree
