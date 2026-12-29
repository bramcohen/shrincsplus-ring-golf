import SignLogOwnerSavedFrame2752
import SignLogOwnerCallCharge2752
import SignLogOwnerInventory2752
import SignLogOwnerFreshLink2752

/-! The paired paid returns advance END and keep all common live records.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Lazy (frame_nat frame_span record)
open Stores.Owner.Heap (Bounds PairedInventory Inventory Update endAt limitAt bump)
open Stores.Owner.LogRows
open Stores.OwnerOffer (Entry)
open PathWire (words CommonRecords)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {d : Height} {j : Nat} {c : Nat → Nat}

structure AtSave (d : Height) (s : MachineState) (j n : Nat) : Prop where
  pc : s.pc = d.seek+576
  paid : s.getReg .x7 = 0
  node : s.getReg .x4 = framePtr j
  addr : s.getReg .x8 = record s j n
  room : endAt s j < limitAt s j

theorem AtSave.charge {n : Nat} (a : AtSave d s j n) (h : Hash) (hi : j < 128) :
    Charge h s (committed d s) 0 3 := by
  have valid := (frame_span hi).load 4 (by decide) (by decide)
  rw [← a.node] at valid
  exact call_charge h (commit_step (commit_at d) a.pc valid a.paid) le_rfl
    (by change ¬ Direct.inside Issue.OwnerExit.windows (d.seek+72); cases d <;> decide)

theorem AtSave.keep {n : Nat} (a : AtSave d s j n) (hi : j < 128) (x : Word)
    (e : Entry x) : words (committed d s) x = words s x ∧
      (committed d s).getMem (x+16) = s.getMem (x+16) := by
  have loc := frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have small : (alignToDword (s.getReg .x4+4)).toNat < 0x104000 := by
    rw [a.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have keep (z : Word) (hz : 0x104000 ≤ z.toNat) :
      (committed d s).getMem z = s.getMem z := by
    have ne : z ≠ alignToDword (s.getReg .x4+4) := by
      intro eq
      rw [eq] at hz
      omega
    change (s.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).getMem z = s.getMem z
    rw [WordMem.setWord32_eq]
    exact MachineState.getMem_setMem_ne ne
  obtain ⟨lo,top,_⟩ := e
  have eight : (8 : Word).toNat = 8 := rfl
  have sixteen : (16 : Word).toNat = 16 := rfl
  rw [words,words,keep x lo,keep (x+8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega),
    keep (x+16) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)]
  exact ⟨rfl,rfl⟩

theorem both_saves (h : Hash) (f : PairedInventory d c s t)
    (lo : 1 ≤ j) (hi : j < 2*d.count)
    (l : AtSave d s j (c j)) (r : AtSave d t j (c j))
    (label : words t (t.getReg .x8) = words s (s.getReg .x8))
    (child : t.getMem (t.getReg .x8+16) = s.getMem (s.getReg .x8+16)) :
    Charge h s (committed d s) 0 3 ∧ Charge h t (committed d t) 0 3 ∧
    PairedInventory d (bump c j 1) (committed d s) (committed d t) := by
  have width := (Stores.Owner.Heap.width d).2
  have small : j < 128 := by omega
  have a := f.left.cells j lo hi
  have b := f.right.cells j lo hi
  have first := committed_update a small l.node l.addr l.room
  have second := committed_update b small r.node r.addr r.room
  have left := l.keep small _ (next_entry a l.room)
  have right := r.keep small _ (next_entry b r.room)
  rw [l.addr,r.addr] at label child
  refine ⟨l.charge h small,r.charge h small,f.append first second lo hi l.room r.room
    ⟨?_,?_⟩ ⟨?_,?_⟩ (right.1.trans (label.trans left.1.symm))
    (right.2.trans (child.trans left.2.symm))⟩
  · exact fun x hx => (l.keep small x (hx.entry f.left)).1
  · exact fun x hx => (l.keep small x (hx.entry f.left)).2
  · exact fun x hx => (r.keep small x (hx.entry f.right)).1
  · exact fun x hx => (r.keep small x (hx.entry f.right)).2

#print axioms AtSave.charge
#print axioms AtSave.keep
#print axioms both_saves
end Alias29.U2752.SignerLog.Scan.TargetStages
