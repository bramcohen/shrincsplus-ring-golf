import SignLogHT3Cursor2752

/-! See docs/reduction/SignLogHT3CursorBill2752.md. -/
namespace Alias29.U2752.HT3.CursorCost
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopBatch (read w small read_congr)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {kid i j p k : Nat} {b : Word}

private theorem stored_cursor {n : Nat}
    (fit : (s.getReg .x16).toNat + 32*n + 32 ≤ 2^24) :
    ((TopSeek.slot s n + 32).truncate 32).toNat = (s.getReg .x16).toNat + 32*n + 32 := by
  have slot : (TopSeek.slot s n).toNat = (s.getReg .x16).toNat + 32*n := by
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*n<2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,slot,
    show (32 : Word).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega : (s.getReg .x16).toNat + 32*n + 32 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem Scan.bill (a : Scan b s t k)
    (before : i = (extractWord32 (s.getMem (TopSeek.stateAddr s)) 0).toNat)
    (after : j = (extractWord32 (t.getMem (TopSeek.stateAddr s)) 0).toNat)
    (cursor : p = (extractWord32 (t.getMem (TopSeek.stateAddr s)) 1).toNat)
    (away : ∀ n, alignToDword (w (addr kid n)) ≠ TopSeek.stateAddr s)
    (stop : (s.getReg .x22).toNat ≤ start kid i s + 32*1492) :
    k + credit kid j p t ≤ 6000 + (start kid i s - (s.getReg .x16).toNat)/8 := by
  cases a with
  | @exhausted n here e bound =>
    rw [e.stored,TopSeek.incWord,(WordMem.extractWord32_replaceWord32_same _ _).2] at cursor
    have zero : p = 0 := cursor
    rw [credit,reserve,if_pos zero,Nat.add_zero]
    exact miss (by omega)
  | @found n here e x y bound fit =>
    rw [e.stored,(WordMem.extractWord32_replaceWord32_other _ _).2,← before] at after
    have same : start kid j t = start kid i s := by
      rw [after]
      unfold start TopBatch.read
      rw [WordMem.getWord32_eq,WordMem.getWord32_eq,e.keep _ (away i)]
    rw [e.stored,(WordMem.extractWord32_replaceWord32_same _ _).2,stored_cursor fit] at cursor
    rw [credit,same,cursor]
    exact hit (by omega)

#print axioms Scan.bill
end Alias29.U2752.HT3.CursorCost
