import Alias29ColumnKG
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

theorem init (sk : SecretKey) :
    let s := initialState candidate .keygen sk
    s.pc = 4096#64 ∧ s.getReg .x2 = 16776448#64 ∧ s.getMem 16776456#64 = 412#64 := by
  have d : dataBase (candidate.image .keygen) = 16776448 := Keygen.facts.2
  unfold initialState
  simp only [d]
  refine ⟨?_,rfl,?_⟩
  · change (MachineState.writeBytesAsWords
      (initialMachine.writeBytesAsWords 16776448#64 keygenData) 0 (bytes sk)).pc = _
    simp [initialMachine]
  change (MachineState.writeBytesAsWords
    (initialMachine.writeBytesAsWords 16776448#64 keygenData) 0 (bytes sk)).getMem _ = _
  rw [getMem_writeBytesAsWords_ne]
  · decide +kernel
  intro k hk he
  simp only [bytes,List.length_map,List.length_range] at hk
  have e := congrArg BitVec.toNat he
  simp only [zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 8*k < 2^64 by omega)] at e
  omega

def begun (s : MachineState) := load (group (setup (launch s)))
theorem beginRun (s : MachineState) (hp : s.pc = 4096#64) (sp : s.getReg .x2 = 16776448#64)
    (hm : s.getMem 16776456#64 = 412#64) :
    (∃ c, Steps Keygen.image s 41 c (begun s)) ∧
    (begun s).pc = 7480#64 ∧ (begun s).getReg .x2 = 16776336#64 ∧
    (begun s).getReg .x13 = 412#64 ∧ (begun s).getReg .x12 = 0 ∧
    (begun s).getReg .x14 = 23552#64 := by
  have ha := run_launch s hp True.intro
  have o : b_setup.res.obligs (launch s) := by
    have e : (launch s).getReg .x2 = 16776448#64 := sp
    simp only [Result.obligs,b_setup.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,e]
    decide
  have hb := run_setup _ rfl o
  have hc := run_group (setup (launch s)) rfl True.intro
  have o' : b_load.res.obligs (group (setup (launch s))) := by
    have e : (group (setup (launch s))).getReg .x21 = 16776448#64 := sp
    simp only [Result.obligs,b_load.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,e]
    decide
  have t : (setup (launch s)).getReg .x6 = 12#64 := rfl
  have pp : (group (setup (launch s))).pc = 8456#64 := by
    have i : (setup (launch s)).getReg .x19 = 18446744073709551615#64 := rfl
    have z : (setup (launch s)).getReg .x22 = 0#64 := rfl
    simp only [group,Result.toState_pc,b_group.res,E.eval,BinOp.eval,CmpOp.eval,i,z,t]
    decide
  have hd := run_load _ pp o'
  refine ⟨⟨_,ha.trans (hb.trans (hc.trans hd))⟩,rfl,?_,?_,?_,?_⟩
  · change s.getReg .x2 + 18446744073709551504#64 = 16776336#64
    rw [sp]; decide
  case refine_4 =>
    change 24576#64 + 18446744073709550592#64 = 23552#64
    decide
  case refine_3 =>
    change rv64_divu ((setup (launch s)).getReg .x22) ((setup (launch s)).getReg .x6) = 0
    rw [t, show (setup (launch s)).getReg .x22 = 0#64 from rfl]
    decide
  change (setup (launch s)).getMem (s.getReg .x2 + 8#64) = _
  rw [sp]
  unfold setup
  rw [Result.toState_getMem_frame]
  · exact hm
  intro p hp'
  change p ∈ [_,_,_,_,_,_,_,_,_,_,_,_] at hp'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
  have e : (launch s).getReg .x2 = 16776448#64 := sp
  rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval,E.eval,BinOp.eval,e] <;> decide
#print axioms beginRun
end Alias29.Images.KeyFloor
