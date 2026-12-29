import SignLogHeadScan2752
import SignLogHeadEntry2752

/-! The scan returns either an advance or one partner and the address of its link. -/
namespace Alias29.U2752.LogHeads.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {im : Image} {s t : MachineState} {d p : Word} {xs : List Word}

def partner (s : MachineState) := pointer s (selected s)

structure Result (s u : MachineState) : Prop where
  regs : RegsPreserved scratch s u
  advance : partner s = 0 → u.pc = (s.getReg .x1 + 48) &&& ~~~1#64 ∧ u.mem = s.mem
  pair : partner s ≠ 0 → u.pc = (s.getReg .x1 + 20) &&& ~~~1#64 ∧
    u.getReg .x16 = partner s + 32 ∧
    u.mem = (s.setWord32 (cur s) ((partner s + 28).truncate 32)).mem

theorem finish (site : Placed im) (h : Ready s) (a : AtSlot s t)
    (valid : accessValid (selected s) 4 = true) :
    ∃ u k, Steps im t k k u ∧ k ≤ 6 ∧ Result s u := by
  let b := (t.setReg .x16 (partner s)).setPC 0x3c3c
  have load : Steps im t 1 1 b := by
    refine one (m := .load .wu .x16 .x23 0#64) (CodeAt.fetch_at site 8 _ rfl t a.pc) rfl rfl ?_
    have eq : pointer t (selected s) = partner s := by
      simp only [partner,pointer,WordMem.getWord32_eq,MachineState.getMem,a.mem]
    rw [Micro.exec,BitVec.add_zero,a.addr,LoadKind.width,if_pos valid,a.pc]
    unfold b
    rw [← eq]
    rfl
  let c := b.setPC (if partner s = 0 then 0x3c40 else 0x3c44)
  have branch : Steps im b 1 1 c := by
    refine one (m := .branch .ne .x16 .x0 8) (CodeAt.fetch_at site 9 _ rfl b rfl) rfl rfl ?_
    change some (b.setPC (if partner s != 0 then 0x3c44 else 0x3c40)) = _
    simp only [bne_iff_ne,ne_eq,ite_not] <;> rfl
  have retAddr := a.regs .x1 (by unfold scratch; decide)
  by_cases empty : partner s = 0
  · have pc : c.pc = 0x3c40 := by unfold c; exact if_pos empty
    let u := c.setPC ((t.getReg .x1 + 48) &&& ~~~1#64)
    have doneStep : Steps im c 1 1 u :=
      one (m := .jalr .x0 .x1 48) (CodeAt.fetch_at site 10 _ rfl c pc) rfl rfl rfl
    refine ⟨u,3,(load.trans branch).trans doneStep,by decide,?_,fun _ => ⟨?_,a.mem⟩,
      fun ne => (ne empty).elim⟩
    · intro x hx
      refine Eq.trans ?_ (a.regs x hx)
      cases x <;> first | rfl | exact absurd hx (by unfold scratch; decide)
    · change (t.getReg .x1 + 48) &&& ~~~1#64 = _
      rw [retAddr]
  · have pc : c.pc = 0x3c44 := by unfold c; exact if_neg empty
    let e := (c.setReg .x23 (partner s + 28)).setPC 0x3c48
    have link : Steps im c 1 1 e := by
      refine one (m := .alu .x23 .add (.reg .x16) (.imm 28)) (CodeAt.fetch_at site 11 _ rfl c pc) rfl rfl ?_
      rw [Micro.exec,pc]
      rfl
    let f := (e.setWord32 (cur s) ((partner s + 28).truncate 32)).setPC 0x3c4c
    have store : Steps im e 1 1 f := by
      refine one (m := .store .w .x4 .x23 28) (CodeAt.fetch_at site 12 _ rfl e rfl) rfl rfl ?_
      have addr : e.getReg .x4 + 28 = cur s := congrArg (· + 28)
        (a.regs .x4 (by unfold scratch; decide))
      rw [Micro.exec,addr,StoreKind.width,if_pos h.cursor]
      rfl
    let g := (f.setReg .x16 (partner s + 32)).setPC 0x3c50
    have offset : Steps im f 1 1 g :=
      one (m := .alu .x16 .add (.reg .x16) (.imm 32)) (CodeAt.fetch_at site 13 _ rfl f rfl) rfl rfl rfl
    let u := g.setPC ((t.getReg .x1 + 20) &&& ~~~1#64)
    have doneStep : Steps im g 1 1 u :=
      one (m := .jalr .x0 .x1 20) (CodeAt.fetch_at site 14 _ rfl g rfl) rfl rfl rfl
    refine ⟨u,6,((((load.trans branch).trans link).trans store).trans offset).trans doneStep,
      le_rfl,?_,fun eq => (empty eq).elim,fun _ => ⟨?_,rfl,?_⟩⟩
    · intro x hx
      refine Eq.trans ?_ (a.regs x hx)
      cases x <;> first | rfl | exact absurd hx (by unfold scratch; decide)
    · change (t.getReg .x1 + 20) &&& ~~~1#64 = _
      rw [retAddr]
    · change (t.setWord32 (cur s) ((partner s + 28).truncate 32)).mem = _
      simp only [WordMem.setWord32_eq,MachineState.setMem,MachineState.getMem,a.mem]

theorem scan (site : Placed im) (h : Ready s) (chain : Chain s (selected s) xs d) :
    ∃ u k, Steps im s k k u ∧ k ≤ 13 ∧ Result s u := by
  obtain ⟨v,i,front,hi,a⟩ := prepare site h
  obtain ⟨u,j,back,hj,out⟩ := finish site h a chain.validSlot
  exact ⟨u,_,front.trans back,by omega,out⟩

theorem exhausted (chain : Chain s (selected s) [] d) (out : Result s t) :
    t.pc = (s.getReg .x1 + 48) &&& ~~~1#64 ∧ t.mem = s.mem := by
  cases chain with
  | nil _ zero => exact out.advance zero

theorem found (chain : Chain s (selected s) (p::xs) d) (out : Result s t) :
    t.pc = (s.getReg .x1 + 20) &&& ~~~1#64 ∧ t.getReg .x16 = p + 32 ∧
    t.mem = (s.setWord32 (cur s) ((p + 28).truncate 32)).mem ∧ Chain s (p+28) xs d := by
  cases chain with
  | cons _ read node tail =>
    have eq : partner s = p := read
    have facts := out.pair (by rw [eq]; exact node.nonzero)
    rw [eq] at facts
    exact ⟨facts.1,facts.2.1,facts.2.2,tail⟩

end Alias29.U2752.LogHeads.Scan
