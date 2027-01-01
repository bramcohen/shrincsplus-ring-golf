import SignLogHeadSites2752

/-! Dispatch the append call at the child of the root, or return to the deeper-row code. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def entryWords : List (BitVec 32) :=
  [0x01426483,0x00648663,0x00026803,0x00008067,0x00826903,
   0x00281993,0x01390933,0x10000893,0x00096803]

abbrev Entry (im : Image) := CodeAt im 0x3c54 entryWords

theorem entrySite : Entry SignerLog.image :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def parent (s : MachineState) := pointer s (s.getReg .x4 + 20)
def loaded (s : MachineState) := (s.setReg .x9 (parent s)).setPC 0x3c58
def bucket (s : MachineState) :=
  pointer s (s.getReg .x4 + 8) + (s.getReg .x16 <<< (2 : Nat))

variable {im : Image} {s : MachineState} {d : Word} {xs : List Word}

theorem readParent (site : Entry im) (pc : s.pc = 0x3c54)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true) :
    Steps im s 1 1 (loaded s) := by
  refine one (m := .load .wu .x9 .x4 20) (CodeAt.fetch_at site 0 _ rfl s pc) rfl rfl ?_
  rw [Micro.exec,LoadKind.width,if_pos valid,pc]
  rfl

theorem deeper (site : Entry im) (pc : s.pc = 0x3c54)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (start : accessValid (s.getReg .x4) 4 = true) (deep : parent s ≠ s.getReg .x6) :
    Steps im s 4 4 (((loaded s).setReg .x16 (pointer s (s.getReg .x4))).setPC
      (s.getReg .x1 &&& ~~~1#64)) := by
  let a := (loaded s).setPC 0x3c5c
  have branch : Steps im (loaded s) 1 1 a := by
    refine one (m := .branch .eq .x9 .x6 12) (CodeAt.fetch_at site 1 _ rfl (loaded s) rfl) rfl rfl ?_
    change some ((loaded s).setPC (if parent s == s.getReg .x6 then 0x3c64 else 0x3c5c)) = _
    simp only [beq_iff_eq,if_neg deep] <;> rfl
  let b := (a.setReg .x16 (pointer s (s.getReg .x4))).setPC 0x3c60
  have load : Steps im a 1 1 b := by
    refine one (m := .load .wu .x16 .x4 0#64) (CodeAt.fetch_at site 2 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show a.getReg .x4 = s.getReg .x4 from rfl,
      LoadKind.width,if_pos start]
    rfl
  have ret : Steps im b 1 1 (b.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    refine one (m := .jalr .x0 .x1 0#64) (CodeAt.fetch_at site 3 _ rfl b rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero]
    rfl
  exact (((readParent site pc valid).trans branch).trans load).trans ret

theorem Chain.validSlot {q : Word} (chain : Chain s q xs d) : accessValid q 4 = true := by
  cases chain with
  | nil ok _ => exact ok
  | cons ok _ _ _ => exact ok

theorem indexed (entry : Entry im) (site : Site im) (pc : s.pc = 0x3c54)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true) (near : parent s = s.getReg .x6)
    (chain : Chain s (bucket s) xs d) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2567 ∧ Outcome (loaded s) t d xs 256 := by
  let a := (loaded s).setPC 0x3c64
  have branch : Steps im (loaded s) 1 1 a := by
    refine one (m := .branch .eq .x9 .x6 12) (CodeAt.fetch_at entry 1 _ rfl (loaded s) rfl) rfl rfl ?_
    change some ((loaded s).setPC (if parent s == s.getReg .x6 then 0x3c64 else 0x3c5c)) = _
    simp only [beq_iff_eq,if_pos near] <;> rfl
  let b := (a.setReg .x18 (pointer s (s.getReg .x4 + 8))).setPC 0x3c68
  have load : Steps im a 1 1 b := by
    refine one (m := .load .wu .x18 .x4 8) (CodeAt.fetch_at entry 4 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,show a.getReg .x4 = s.getReg .x4 from rfl,LoadKind.width,if_pos limit]
    rfl
  let c := (b.setReg .x19 (s.getReg .x16 <<< (2 : Nat))).setPC 0x3c6c
  have shift : Steps im b 1 1 c :=
    one (m := .alu .x19 .sll (.reg .x16) (.imm 2)) (CodeAt.fetch_at entry 5 _ rfl b rfl) rfl rfl rfl
  let e := (c.setReg .x18 (bucket s)).setPC 0x3c70
  have add : Steps im c 1 1 e :=
    one (m := .alu .x18 .add (.reg .x18) (.reg .x19)) (CodeAt.fetch_at entry 6 _ rfl c rfl) rfl rfl rfl
  let f := (e.setReg .x17 256).setPC 0x3c74
  have init : Steps im e 1 1 f :=
    one (m := .alu .x17 .add (.reg .x0) (.imm 256)) (CodeAt.fetch_at entry 7 _ rfl e rfl) rfl rfl rfl
  let g := (f.setReg .x16 (pointer s (bucket s))).setPC 0x3c78
  have head : Steps im f 1 1 g := by
    refine one (m := .load .wu .x16 .x18 0#64) (CodeAt.fetch_at entry 8 _ rfl f rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show f.getReg .x18 = bucket s from rfl,
      LoadKind.width,if_pos chain.validSlot]
    rfl
  have front : Steps im s 7 7 g :=
    ((((((readParent entry pc valid).trans branch).trans load).trans shift).trans add).trans init).trans head
  have same : Same (loaded s) g := by
    refine ⟨?_,rfl⟩
    intro x hx
    cases x <;> first | rfl | exact absurd hx (by unfold clobber; decide)
  obtain ⟨t,k,run,cost,out⟩ := walk site (chain.keep (t := g) rfl)
    (r := 256) ⟨rfl,rfl,rfl,rfl⟩ (by decide) (by decide)
  exact ⟨t,_,front.trans run,by omega,Outcome.pre same same.accept.symm out⟩

end Alias29.U2752.LogHeads.Append
