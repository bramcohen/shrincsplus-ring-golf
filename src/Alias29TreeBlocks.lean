import Alias29TreeCommon

set_option debug.skipKernelTC false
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
shrincs_block b0 := symRun {noAlias:=true} (segment 0 20) 4096#64 24
shrincs_block b20 := symRun {noAlias:=true} (segment 20 3) 4096#64 24
shrincs_block b23 := symRun {noAlias:=true} (segment 23 4) 4096#64 24
shrincs_block b27 := symRun {noAlias:=true} (segment 27 5) 4096#64 24
shrincs_block b33 := symRun {noAlias:=true} (segment 33 1) 4096#64 24
shrincs_block b40 := symRun {noAlias:=true} (segment 40 2) 4096#64 24
shrincs_block b43 := symRun {noAlias:=true} (segment 43 7) 4096#64 24
shrincs_block b51 := symRun {noAlias:=true} (segment 51 5) 4096#64 24
shrincs_block b57 := symRun {noAlias:=true} (segment 57 13) 4096#64 24
shrincs_block b70 := symRun {noAlias:=true} (segment 70 3) 4096#64 24
shrincs_block b74 := symRun {noAlias:=true} (segment 74 12) 4096#64 24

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
shrincs_block lp := symRun {} ((unpack 32 7 Sections.CODE_leaf_pos).take 6) 4096#64 10
#print axioms jump73
end Alias29.Images.Tree
