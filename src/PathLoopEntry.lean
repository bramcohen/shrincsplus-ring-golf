import PathLoopStages

/-! §3.4. A one-instruction entry for a nonempty path. Skip the
shared merge routine and enter the counted loop immediately after it. -/

namespace Alias29.U2752.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open PathMerge
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

def code : List (BitVec 32) := 0x0780006f :: program

variable {s : MachineState} {ptr : Word} {j : Nat} {x : Node} {im : Image} {rs : List Row}

theorem enter (hc : CodeAt im s.pc code) (pos : 0 < rs.length)
    (len : rs.length < 2^64) (small : j < 2^64)
    (p : s.getReg .x18 = ptr) (i : s.getReg .x19 = BitVec.ofNat 64 j)
    (n : s.getReg .x20 = BitVec.ofNat 64 rs.length) (data : Rows s ptr rs)
    (node : Current s x) :
    let t := s.setPC (s.pc + 120)
    Steps im s 1 1 t ∧ Layout im t.pc ∧ Ready t.pc ptr j rs x t := by
  have op : fetch im s = some (.base (.JAL .x0 120)) := hc.fetch s rfl
  have site := layout hc.tail
  rw [BitVec.add_assoc] at site
  have f : Kept s (s.setPC (s.pc + 120)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨.step op rfl (.refl _), site, ⟨⟨by rw [target, if_neg pos.ne'], p, i, n,
    ⟨node.1, node.2.1, node.2.2⟩⟩,data.keep f,small,len⟩⟩

theorem start (hc : CodeAt im s.pc code) (pos : 0 < rs.length)
    (len : rs.length < 2^64) (small : j < 2^64)
    (p : s.getReg .x18 = ptr) (i : s.getReg .x19 = BitVec.ofNat 64 j)
    (n : s.getReg .x20 = BitVec.ofNat 64 rs.length) (data : Rows s ptr rs)
    (node : Current s x) :
    SimRun im s (path j x rs) (1 + (cost j rs.length).steps)
      (fun t y c => Done (s.pc + 120) ptr j rs.length s t y ∧
        c = ExecCost.add ⟨1,1,0,0⟩ (cost j rs.length)) := by
  obtain ⟨entry,loc,ready⟩ := enter hc pos len small p i n data node
  refine (SimRun.steps_then entry (run loc ready)).conseq le_rfl ?_
  rintro t y c ⟨_,⟨out,rfl⟩,_,rfl⟩ _
  exact ⟨⟨out.toPosition, out.regs, out.mem⟩,rfl⟩

namespace Example

/-- The low two bits of 13 require a swap, then no swap. Both inputs
to the first merge have bit 128 set. Two direction bits remain. -/
def first : Row := ⟨3, 4, 2^128 + 6*2^64 + 5⟩
def second : Row := ⟨7, 8, 10*2^64 + 9⟩
def seed : Node := 2^128 + 2*2^64 + 1
def image : Image := ⟨code, []⟩

def entry : MachineState :=
  let s := ((initialMachine.setReg .x10 1).setReg .x11 2).setReg .x12 1
  let t := ((s.setReg .x18 8192).setReg .x19 13).setReg .x20 2
  t.writeWords 8192 [3,4,5,6,1,7,8,9,10,0]

theorem records : Rows entry 8192 [first,second] := by
  rw [Rows, Rows, Rows]
  exact ⟨⟨by decide, by decide, by decide, rfl,rfl,rfl,rfl,rfl⟩,
    ⟨by decide, by decide, by decide, rfl,rfl,rfl,rfl,rfl⟩,trivial⟩

theorem two :
    SimRun image entry (path 13 seed [first,second]) 98
      (fun t y c => t.pc = 0x10d8 ∧ t.getReg .x18 = 8272 ∧ t.getReg .x19 = 3 ∧
        t.getReg .x20 = 0 ∧ Current t y ∧ Kept entry t ∧ c = ⟨98,362,2,2⟩) := by
  have hc : CodeAt image entry.pc code := CodeAt.self code (by decide)
  have node : Current entry seed := ⟨rfl,rfl,rfl⟩
  have r := start hc (rs := [first,second]) (by decide) (by decide)
    (j := 13) (by decide) rfl rfl rfl records node
  refine r.conseq (by decide) ?_
  rintro t y c ⟨out,rfl⟩ _
  exact ⟨out.here,out.data,out.index,out.count,out.node,out.toKept,rfl⟩

end Example
#print axioms start
#print axioms Example.two
end Alias29.U2752.PathLoop
