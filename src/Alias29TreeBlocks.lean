import Alias29SymIrAbbrev
import Alias29TreeCommon
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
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
abbrev b0.res : Result :=
  ⟨⟨{ RegFile.init with r2 := (bA (eR .x2) (eC 0xffffffffffffff90)), r8 := (eR .x10), r9 := (eR .x11), r18 := (eR .x12), r19 := (eR .x13), r20 := (eR .x14), r21 := (eR .x15), r22 := (eC 0) }, [((mA .x2 0xfffffffffffffff0), (eR .x16)), ((mA .x2 0xffffffffffffffe0), (eR .x25)), ((mA .x2 0xffffffffffffffd8), (eR .x24)), ((mA .x2 0xffffffffffffffd0), (eR .x23)), ((mA .x2 0xffffffffffffffc8), (eR .x22)), ((mA .x2 0xffffffffffffffc0), (eR .x21)), ((mA .x2 0xffffffffffffffb8), (eR .x20)), ((mA .x2 0xffffffffffffffb0), (eR .x19)), ((mA .x2 0xffffffffffffffa8), (eR .x18)), ((mA .x2 0xffffffffffffffa0), (eR .x9)), ((mA .x2 0xffffffffffffff98), (eR .x8)), ((mA .x2 0xffffffffffffff90), (eR .x1))], [.valid (mA .x2 0xfffffffffffffff0) 8, .valid (mA .x2 0xffffffffffffffe0) 8, .valid (mA .x2 0xffffffffffffffd8) 8, .valid (mA .x2 0xffffffffffffffd0) 8, .valid (mA .x2 0xffffffffffffffc8) 8, .valid (mA .x2 0xffffffffffffffc0) 8, .valid (mA .x2 0xffffffffffffffb8) 8, .valid (mA .x2 0xffffffffffffffb0) 8, .valid (mA .x2 0xffffffffffffffa8) 8, .valid (mA .x2 0xffffffffffffffa0) 8, .valid (mA .x2 0xffffffffffffff98) 8, .valid (mA .x2 0xffffffffffffff90) 8]⟩, (eC 0x1050), .endOfCode, 20, 20⟩
theorem b0 : (symRun {noAlias:=true} (segment 0 20) 4096#64 24) = some b0.res := by rfl
abbrev b20.res : Result :=
  let e0 := (bE (eR .x22) (eC 12))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (eC 12) }, [], []⟩, (.ite .ne e0 (eC 0) (eC 0x1034) (eC 0x100c)), .branch, 3, 6⟩
theorem b20 : (symRun {noAlias:=true} (segment 20 3) 4096#64 24) = some b20.res := by rfl
abbrev b23.res : Result :=
  let e0 := (bD (eR .x19) (eR .x6))
  let e1 := (bD (eR .x22) (eR .x6))
  ⟨⟨{ RegFile.init with r5 := e0, r12 := e1, r23 := (eC 0x6000) }, [], []⟩, (.ite .eq e1 e0 (eC 0x1028) (eC 0x1010)), .branch, 4, 10⟩
theorem b23 : (symRun {noAlias:=true} (segment 23 4) 4096#64 24) = some b23.res := by rfl
abbrev b27.res : Result :=
  let e0 := (bA (eR .x23) (eC 0xfffffffffffffc00))
  ⟨⟨{ RegFile.init with r10 := (eR .x8), r11 := (eR .x9), r13 := (.ld (bA (eR .x21) (eC 8))), r14 := e0, r23 := e0 }, [], [.valid (mA .x21 8) 8]⟩, (eC 0x1014), .endOfCode, 5, 5⟩
theorem b27 : (symRun {noAlias:=true} (segment 27 5) 4096#64 24) = some b27.res := by rfl
abbrev b33.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (eR .x22) (eR .x19) (eC 0x101c) (eC 0x1004)), .branch, 1, 1⟩
theorem b33 : (symRun {noAlias:=true} (segment 33 1) 4096#64 24) = some b33.res := by rfl
abbrev b40.res : Result :=
  ⟨⟨{ RegFile.init with r13 := (eC 0) }, [], []⟩, (.ite .ne (eR .x22) (eR .x20) (eC 0x100c) (eC 0x1008)), .branch, 2, 2⟩
theorem b40 : (symRun {noAlias:=true} (segment 40 2) 4096#64 24) = some b40.res := by rfl
abbrev b43.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (eR .x8), r11 := (eR .x9), r12 := (eR .x22), r14 := (.ld (bA (eR .x21) (eC 24))), r15 := (bA (.ld (bA (eR .x21) (eC 32))) (eC 0xffffffffffffffff)), r16 := (eR .x23) }, [], [.valid (mA .x21 32) 8, .valid (mA .x21 24) 8]⟩, (eC 0x101c), .endOfCode, 7, 7⟩
theorem b43 : (symRun {noAlias:=true} (segment 43 7) 4096#64 24) = some b43.res := by rfl
abbrev b51.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (eR .x22), r11 := (.ld (bA (eR .x21) (eC 104))), r13 := (eR .x10), r14 := (eR .x11), r15 := (eR .x12) }, [], [.valid (mA .x21 104) 8]⟩, (eC 0x1014), .endOfCode, 5, 5⟩
theorem b51 : (symRun {noAlias:=true} (segment 51 5) 4096#64 24) = some b51.res := by rfl
abbrev b57.res : Result :=
  let e0 := (bA (eR .x21) (eC 8))
  let e1 := (.ld e0)
  let e2 := (.ld (eR .x21))
  let e3 := (bS e2 (eR .x11))
  let e4 := (bL (eC 1) e3)
  let e5 := (bA (eR .x22) (eC 1))
  let e6 := (bA e4 (eR .x10))
  let e7 := (bL e6 (eC 5))
  let e8 := (bA (eR .x18) e7)
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e4, r22 := e5 }, [(⟨(some e8), 16#64⟩, (eR .x15)), (⟨(some e8), 8#64⟩, (eR .x14)), (⟨(some e8), 0#64⟩, (eR .x13))], [.ne (mA .x21 8) ⟨(some e8), 0#64⟩, .ne (mA .x21 8) ⟨(some e8), 8#64⟩, .ne (mA .x21 8) ⟨(some e8), 16#64⟩, .valid (mA .x21 8) 8, .valid ⟨(some e8), 16#64⟩ 8, .valid ⟨(some e8), 8#64⟩ 8, .valid ⟨(some e8), 0#64⟩ 8, .valid (mA .x21 0) 8]⟩, (.ite .ltu e5 e1 (eC 0xf6c) (eC 0x1034)), .branch, 13, 13⟩
theorem b57 : (symRun {noAlias:=true} (segment 57 13) 4096#64 24) = some b57.res := by rfl
abbrev b70.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (.ld (bA (eR .x2) (eC 96))), r11 := (eR .x18), r12 := (eR .x9) }, [], [.valid (mA .x2 96) 8]⟩, (eC 0x100c), .endOfCode, 3, 3⟩
theorem b70 : (symRun {noAlias:=true} (segment 70 3) 4096#64 24) = some b70.res := by rfl
abbrev b74.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (eR .x2)), r2 := (bA (eR .x2) (eC 112)), r8 := (.ld (bA (eR .x2) (eC 8))), r9 := (.ld (bA (eR .x2) (eC 16))), r18 := (.ld (bA (eR .x2) (eC 24))), r19 := (.ld (bA (eR .x2) (eC 32))), r20 := (.ld (bA (eR .x2) (eC 40))), r21 := (.ld (bA (eR .x2) (eC 48))), r22 := (.ld (bA (eR .x2) (eC 56))), r23 := (.ld (bA (eR .x2) (eC 64))), r24 := (.ld (bA (eR .x2) (eC 72))), r25 := (.ld (bA (eR .x2) (eC 80))) }, [], [.valid (mA .x2 80) 8, .valid (mA .x2 72) 8, .valid (mA .x2 64) 8, .valid (mA .x2 56) 8, .valid (mA .x2 48) 8, .valid (mA .x2 40) 8, .valid (mA .x2 32) 8, .valid (mA .x2 24) 8, .valid (mA .x2 16) 8, .valid (mA .x2 8) 8, .valid (mA .x2 0) 8]⟩, (eC 0x1030), .endOfCode, 12, 12⟩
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
abbrev lp.res : Result :=
  let e0 := (bU (eR .x10) (eR .x11))
  let e1 := (bA e0 (eC 0xffffffffffffffff))
  ⟨⟨{ RegFile.init with r5 := e1, r10 := (bS (eR .x10) (bN (bR (eR .x11) (eC 1)) e1)), r11 := (bS (eC 0) e1) }, [], []⟩, (eC 0x1018), .endOfCode, 6, 6⟩
theorem lp : (symRun {} ((unpack 32 7 Sections.CODE_leaf_pos).take 6) 4096#64 10) = some lp.res := by rfl
#print axioms jump73
end Alias29.Images.Tree
