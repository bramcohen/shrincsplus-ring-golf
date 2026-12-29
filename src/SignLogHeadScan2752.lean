import SignLogHeadSites2752

/-! Select the first indexed slot or the saved successor slot. -/
namespace Alias29.U2752.LogHeads.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def scanWords : List (BitVec 32) :=
  [0x018a6a83,0x00620463,0x00008067,0x01c26b83,0x000b9863,
   0x00846b83,0x002a9a93,0x015b8bb3,0x000be803,0x00081463,
   0x03008067,0x01c80b93,0x01722e23,0x02080813,0x01408067]

abbrev Placed (im : Image) := CodeAt im 0x3c18 scanWords

theorem scanSite : Placed SignerLog.image :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def label (s : MachineState) := pointer s (s.getReg .x20 + 24)
def tagged (s : MachineState) := (s.setReg .x21 (label s)).setPC 0x3c1c
def cur (s : MachineState) := s.getReg .x4 + 28
def saved (s : MachineState) := pointer s (cur s)
def firstSlot (s : MachineState) :=
  pointer s (s.getReg .x8 + 8) + (label s <<< (2 : Nat))
def selected (s : MachineState) := if saved s = 0 then firstSlot s else saved s

structure Ready (s : MachineState) : Prop where
  pc : s.pc = 0x3c18
  valid : accessValid (s.getReg .x20 + 24) 4 = true
  root : s.getReg .x4 = s.getReg .x6
  cursor : accessValid (cur s) 4 = true
  limit : saved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true

def scratch : List Reg := [.x16,.x21,.x23]

structure AtSlot (s t : MachineState) : Prop where
  pc : t.pc = 0x3c38
  addr : t.getReg .x23 = selected s
  mem : t.mem = s.mem
  regs : RegsPreserved scratch s t

variable {im : Image} {s : MachineState}

theorem readLabel (site : Placed im) (pc : s.pc = 0x3c18)
    (valid : accessValid (s.getReg .x20 + 24) 4 = true) :
    Steps im s 1 1 (tagged s) := by
  refine one (m := .load .wu .x21 .x20 24) (CodeAt.fetch_at site 0 _ rfl s pc) rfl rfl ?_
  rw [Micro.exec,LoadKind.width,if_pos valid,pc]
  rfl

theorem deeper (site : Placed im) (pc : s.pc = 0x3c18)
    (valid : accessValid (s.getReg .x20 + 24) 4 = true) (deep : s.getReg .x4 ≠ s.getReg .x6) :
    Steps im s 3 3 ((tagged s).setPC (s.getReg .x1 &&& ~~~1#64)) := by
  let a := (tagged s).setPC 0x3c20
  have branch : Steps im (tagged s) 1 1 a := by
    refine one (m := .branch .eq .x4 .x6 8) (CodeAt.fetch_at site 1 _ rfl (tagged s) rfl) rfl rfl ?_
    change some ((tagged s).setPC (if s.getReg .x4 == s.getReg .x6 then 0x3c24 else 0x3c20)) = _
    simp only [beq_iff_eq,if_neg deep] <;> rfl
  have ret : Steps im a 1 1 (a.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    refine one (m := .jalr .x0 .x1 0#64) (CodeAt.fetch_at site 2 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero]
    rfl
  exact ((readLabel site pc valid).trans branch).trans ret

theorem prepare (site : Placed im) (h : Ready s) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7 ∧ AtSlot s t := by
  let a := (tagged s).setPC 0x3c24
  have branch : Steps im (tagged s) 1 1 a := by
    refine one (m := .branch .eq .x4 .x6 8) (CodeAt.fetch_at site 1 _ rfl (tagged s) rfl) rfl rfl ?_
    change some ((tagged s).setPC (if s.getReg .x4 == s.getReg .x6 then 0x3c24 else 0x3c20)) = _
    simp only [beq_iff_eq,if_pos h.root] <;> rfl
  let b := (a.setReg .x23 (saved s)).setPC 0x3c28
  have load : Steps im a 1 1 b := by
    refine one (m := .load .wu .x23 .x4 28) (CodeAt.fetch_at site 3 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,show a.getReg .x4 + 28 = cur s from rfl,LoadKind.width,if_pos h.cursor]
    rfl
  let c := b.setPC (if saved s = 0 then 0x3c2c else 0x3c38)
  have test : Steps im b 1 1 c := by
    refine one (m := .branch .ne .x23 .x0 16) (CodeAt.fetch_at site 4 _ rfl b rfl) rfl rfl ?_
    change some (b.setPC (if saved s != 0 then 0x3c38 else 0x3c2c)) = _
    simp only [bne_iff_ne,ne_eq,ite_not] <;> rfl
  have front := (((readLabel site h.pc h.valid).trans branch).trans load).trans test
  by_cases empty : saved s = 0
  · have pc : c.pc = 0x3c2c := by unfold c; exact if_pos empty
    let d := (c.setReg .x23 (pointer s (s.getReg .x8 + 8))).setPC 0x3c30
    have limit : Steps im c 1 1 d := by
      refine one (m := .load .wu .x23 .x8 8) (CodeAt.fetch_at site 5 _ rfl c pc) rfl rfl ?_
      rw [Micro.exec,show c.getReg .x8 = s.getReg .x8 from rfl,
        LoadKind.width,if_pos (h.limit empty),pc]
      rfl
    let e := (d.setReg .x21 (label s <<< (2 : Nat))).setPC 0x3c34
    have shift : Steps im d 1 1 e :=
      one (m := .alu .x21 .sll (.reg .x21) (.imm 2)) (CodeAt.fetch_at site 6 _ rfl d rfl) rfl rfl rfl
    let f := (e.setReg .x23 (firstSlot s)).setPC 0x3c38
    have add : Steps im e 1 1 f :=
      one (m := .alu .x23 .add (.reg .x23) (.reg .x21)) (CodeAt.fetch_at site 7 _ rfl e rfl) rfl rfl rfl
    refine ⟨f,7,((front.trans limit).trans shift).trans add,le_rfl,rfl,?_,rfl,?_⟩
    · unfold selected; rw [if_pos empty] <;> rfl
    · intro x hx
      cases x <;> first | rfl | exact absurd hx (by unfold scratch; decide)
  · refine ⟨c,4,front,by decide,?_,?_,rfl,?_⟩
    · unfold c; exact if_neg empty
    · unfold selected; rw [if_neg empty] <;> rfl
    · intro x hx
      cases x <;> first | rfl | exact absurd hx (by unfold scratch; decide)

end Alias29.U2752.LogHeads.Scan
