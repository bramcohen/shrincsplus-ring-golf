import SignLogOwnerOpening2752
import SignLogOwnerCells2752
import SignPathSelectors

/-! Compare the two opening selectors at the physical addresses
and use the same winning answer for both mark lookups. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Reveal.Opening (Row half quarter record)
open Reveal (lowerValue)
open PathWire (MenuLinks)
open PackValue (triple addr)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

structure ReadCells (s t : MachineState) (a : BitVec 256) : Prop where
  root : t.getReg .x17 = s.getReg .x17
  selector : ∀ r : Row, t.getByte r.slot = s.getByte r.slot
  halves : ∀ b, Row.half.child t (s.getReg .x17) b = Row.half.child s (s.getReg .x17) b
  quarters : ∀ b, Row.quarter.child t (half s) b = Row.quarter.child s (half s) b
  first : ∀ x, x = Row.half.sibling s (s.getReg .x17) → record t x = record s x
  second : ∀ x, x = Row.quarter.sibling s (half s) → record t x = record s x
  nonce : t.getWord32 (quarter s+48) = s.getWord32 (quarter s+48)
  marks : ∀ i, lowerValue t (winningMark a i) = lowerValue s (winningMark a i)

variable {s t : MachineState} {a : BitVec 256}

theorem ReadCells.side (c : ReadCells s t a) (r : Row) : r.side t = r.side s := by
  rw [Row.side,Row.side,c.selector]

theorem ReadCells.selected (c : ReadCells s t a) : half t = half s := by
  rw [half,half,Row.chosen,Row.chosen,c.root,c.side,c.halves]

theorem ReadCells.menu (c : ReadCells s t a) (menu : MenuLinks s) : MenuLinks t := by
  constructor
  · intro b
    rw [c.root,c.halves]
    exact menu.halves b
  · intro b
    rw [c.selected,c.quarters]
    exact menu.quarters b

theorem ReadCells.opening (c : ReadCells s t a) : OpeningReads s t a a := by
  refine ⟨?_,?_,?_,c.marks⟩
  · refine Eq.trans ?_ (c.first _ rfl)
    rw [Row.sibling,Row.sibling,c.root,c.side,c.halves]
  · refine Eq.trans ?_ (c.second _ rfl)
    rw [Row.sibling,Row.sibling,c.selected,c.side,c.quarters]
  · have q : quarter t = quarter s := by
      rw [quarter,quarter,Row.chosen,Row.chosen,c.selected,c.side,c.quarters]
    rw [q,c.nonce]

theorem fixed_triples
    (same : ∀ x : Word, (0x70000 ≤ x.toNat ∧ x.toNat < 0x70030) ∨
      (0x70060 ≤ x.toNat ∧ x.toNat < 0x70480) → t.getMem x = s.getMem x)
    (i : ℕ) (hi : i < 48) (two : i ≠ 2) (three : i ≠ 3) :
    triple t.mem i = triple s.mem i := by
  have pos : (addr i).toNat = 0x70000 + 24*i := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have limb (k : Word) (hk : k.toNat ≤ 16) : t.mem (addr i+k) = s.mem (addr i+k) := by
    apply same
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have low := limb 0 (by decide)
  rw [show addr i + 0 = addr i from BitVec.add_zero _] at low
  rw [triple,triple,limb 16 (by decide),limb 8 (by decide),low]

#print axioms ReadCells.side
#print axioms ReadCells.selected
#print axioms ReadCells.menu
#print axioms ReadCells.opening
#print axioms fixed_triples
end Alias29.U2752.Signer.Scan.OwnerFinish
