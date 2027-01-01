import SignLogCapReplant2752

/-! See docs/reduction/SignLogCapNewTag2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {P : Word → Prop} {x d : Word} {s t : MachineState} {l : Tree}
    {b : Bool} {y : RowLabel}

theorem Pool.disjoint (pool : Pool P) (cell : LinkCell P d) (hx : P x) : Separate d x := by
  have away := (pool.link cell).2.2 x hx
  have e := pool.entry x hx
  unfold Entry at e
  have off : (8 : Word).toNat = 8 := rfl
  have pos : (x+8).toNat = x.toNat+8 := BitVec.toNat_add_of_lt (by omega)
  constructor <;> intro eq <;> have := congrArg BitVec.toNat eq <;> omega

theorem Pool.tag (pool : Pool P) (cell : LinkCell P d) (hx : P x) (ne : d ≠ x+28) :
    alignToDword (x+24) ≠ alignToDword d := by
  have e := pool.entry x hx
  unfold Entry at e
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (alignToDword (x+24)).toNat = x.toNat+24 := by
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  intro eq
  rw [eq] at pos
  rcases cell with ⟨_,_,away⟩|⟨q,hq,rfl⟩
  · have := away x hx
    omega
  have f := pool.entry q hq
  unfold Entry at f
  have link : (28 : Word).toNat = 28 := rfl
  rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)] at pos
  have same : q = x := BitVec.eq_of_toNat_eq (by omega)
  exact ne (congrArg (· + 28) same)

theorem Inserted.newTag (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (hx : P x) (ne : d ≠ x+28)
    (node : s.getReg .x4 = (Site.owner l).childFrame b) (data : Record s x y) :
    Record (raised ((Site.owner l).returned t)) x y ∧
    Append.pointer (raised ((Site.owner l).returned t)) (x+24) = Append.pointer s (x+24) := by
  have frame := ins.treeFrame pool cell node
  constructor
  · unfold Record
    rw [frame.first x hx,frame.second x hx]
    exact data
  have e := pool.entry x hx
  unfold Entry at e
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (alignToDword (x+24)).toNat = x.toNat+24 := by
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have low : alignToDword (x+24) ≠ alignToDword (t.getReg .x4+4) := by
    rw [ins.regs .x4 (by decide),node]
    have near : (alignToDword ((Site.owner l).childFrame b+4)).toNat < 0x104000 := by
      cases l <;> cases b <;> decide
    intro eq
    rw [eq] at pos
    omega
  have keep : (raised ((Site.owner l).returned t)).getMem (alignToDword (x+24)) =
      s.getMem (alignToDword (x+24)) := by
    change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getMem _ = _
    refine Eq.trans (b := t.getMem (alignToDword (x+24))) ?_ ?_
    · exact MachineState.getMem_setMem_ne low
    · exact (congrFun ins.mem _).trans (MachineState.getMem_setMem_ne (pool.tag cell hx ne))
  unfold Append.pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep]

end Alias29.U2752.LogHeads.Bucket.Site
