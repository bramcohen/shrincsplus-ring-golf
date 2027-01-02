import VerifierForwardInputs
import VerifierGuardCall
import Uniform2754CallsAddress

/-! Numeric addresses from the saved row words. The private two-row
address format includes a nonce. The guard serial uses row 45. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
open Uniform2752.Digest (Accepted)

/-- The serial without a nonce. Degree zero starts at 256. -/
def address (row site degree : Nat) := row * 2^26 + site * 2^14 + (degree+1) * 2^8

variable {a : Accepted} {s t : MachineState} {w : Word}

/-- On rows 0 and 1 either stored halfword fits the private ring's
eight-bit site field. The selector is false for the active column. -/
theorem Position.site {j : Fin 2} (p : Position a j.val w) (other : Bool) :
    (extractHalfword w other.toNat).toNat =
      (if other then sibling (seed a) (route a) j.val else column (seed a) (route a) (j.val+1)) ∧
    (extractHalfword w other.toNat).toNat < 256 := by
  have width : 2^(depth a+j.val+1) ≤ 256 := by
    have small : depth a ≤ 6 := by
      unfold depth Images.Fields.height
      dsimp only
      split_ifs <;> decide
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show depth a+j.val+1 ≤ 8 by omega)
  cases other
  · exact ⟨p.own, ((lt_min_iff.mp p.own_lt).1).trans_le width⟩
  · exact ⟨p.sib, ((lt_min_iff.mp p.sib_lt).1).trans_le width⟩

/-- The selected column gives the site in the existing private-ring
packet layout, for any legal degree, nonce, position and labels. -/
theorem Position.wire {j : Fin 2} (p : Position a j.val w) (other : Bool)
    (d : Fin 8) (n : Fin 5)
    (pos : Uniform2754.Calls.Wire.Position) (x y : Uniform2754.Calls.Wire.Label) :
    let site : Fin 256 := ⟨(extractHalfword w other.toNat).toNat, (p.site other).2⟩
    (Uniform2754.Calls.Wire.Ring.mk pos j site d n x y).serial =
      address j.val (if other then sibling (seed a) (route a) j.val
        else column (seed a) (route a) (j.val+1)) d.val + n.val * 2^32 := by
  dsimp only [Uniform2754.Calls.Wire.Ring.serial, address]
  rw [(p.site other).1]
  omega

private theorem serial_word (x : BitVec 16) :
    ((45#64 <<< (26 : Nat)) + (x.zeroExtend 64 <<< (14 : Nat)) + 256).toNat =
      address 45 x.toNat 0 := by
  have := x.isLt
  simp only [address, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    show (256 : Word).toNat = 256 from rfl]
  omega

private theorem add_degree {base d : Word} {c : Nat} (b : base.toNat = address 45 c 0)
    (hc : c < 2049) (hd : d.toNat ≤ 22) (k : Nat) (hk : k ≤ 13) :
    (base + ((d + BitVec.ofNat 64 k) <<< (8 : Nat))).toNat =
      address 45 c (d.toNat+k) := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_add, BitVec.toNat_ofNat, b]
  unfold address
  omega

theorem Inputs.serial_nat (p : Inputs s a) :
    (serial s).toNat = address 45 (column (seed a) (route a) 46) 0 := by
  have r := (item_read p.bounded 45).1.own
  rw [p.owner, p.path] at r
  rw [serial, serial_word, r]

theorem Inputs.first_serial (p : Inputs s a) :
    (firstSerial s).toNat = address 45 (column (seed a) (route a) 46) (value a 46 + 12) := by
  have site := column_lt ((seed_small a).trans (by decide : 64 < 2049)) (route a) 46
  have small := p.last.1.trans_le p.last.2.1
  have r := add_degree p.serial_nat site small 12 (by decide)
  rw [p.last.1] at r
  exact r

/-- The guard starts at the active halfword in row 45. The current
degree adds the separate guard digit to the cap byte of that row. -/
theorem Guard.serials (g : Guard s t) (p : Inputs s a) :
    let c := column (seed a) (route a) 46
    (t.getReg .x29).toNat = address 45 c 0 ∧
    (t.getReg .x24).toNat = address 45 c 34 ∧
    (t.getReg .x28).toNat = address 45 c (value a 46 + rowCap 45) := by
  have site := column_lt ((seed_small a).trans (by decide : 64 < 2049)) (route a) 46
  have small := p.last.1.trans_le p.last.2.1
  refine ⟨(congrArg BitVec.toNat g.base).trans p.serial_nat, ?_, ?_⟩
  · rw [g.limit, BitVec.toNat_add, p.serial_nat, show (8704 : Word).toNat = 8704 from rfl]
    unfold address
    omega
  · have r := add_degree p.serial_nat site small 13 (by decide)
    rw [p.last.1] at r
    exact (congrArg BitVec.toNat g.current).trans r

/-- A complete interpreted forward pass, from the first ring instruction
to the guard entry. No HASH is executed in this interval. -/
theorem to_positions (hp : s.pc = 6496) (p : Inputs s a) :
    ∃ t k, Steps image s k k t ∧ 918 ≤ k ∧ k ≤ 1010 ∧ Guard s t ∧
      ∀ i, i < 46 → Position a i (t.getMem (slot i)) := by
  obtain ⟨t, k, path, lo, hi, g⟩ := to_guard hp
  exact ⟨t, k, path, lo, hi, g, fun _ h => g.position p h⟩

end Alias29.U2752.Verifier.Forward
