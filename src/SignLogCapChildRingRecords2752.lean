import SignRingColumns2752
import SignLogCapChildRingWords2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

def dest (i : Nat) := w (8192+32*i)
def radix (i : Nat) := if i = 0 then 135 else 131

def Stored (s : MachineState) (i : Nat) :=
  (s.getMem (dest i + 16) ++ (s.getMem (dest i + 8) ++ s.getMem (dest i))).toNat <
    2^121 * radix i

def Preserved (s t : MachineState) :=
  ∀ i, i < 47 → Stored s i → Stored t i

theorem Preserved.trans (a : Preserved s t) (b : Preserved t u) : Preserved s u :=
  fun i hi old => b i hi (a i hi old)

theorem lane (hi : i < 47) {x : Word} (hx : x.toNat ≤ 16) :
    (dest i + x).toNat = 8192 + 32*i + x.toNat := by
  unfold dest w
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem dest_nat (hi : i < 47) : (dest i).toNat = 8192 + 32*i := by
  unfold dest w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Stored.move (old : Stored s i) (hi : i < 47)
    (same : ∀ x : Word, x.toNat ≤ 16 → t.getMem (dest i+x) = s.getMem (dest i+x)) :
    Stored t i := by
  have first := same 0 (by decide)
  rw [add_zero] at first
  unfold Stored
  rw [same 16 (by decide),same 8 (by decide),first]
  exact old

theorem offRecords (same : ∀ x : Word, 8192 ≤ x.toNat → x.toNat < 9696 →
    t.getMem x = s.getMem x) : Preserved s t := by
  intro i hi old
  apply old.move hi
  intro x hx
  apply same <;> rw [lane hi hx] <;> omega

theorem offPacket (same : LogCharge.OffPacket s t) : Preserved s t :=
  offRecords fun x hx _ => same x (by omega)

theorem slot_dest (i : Nat) : slot i = dest (i+1) := by
  unfold slot dest
  rw [show 8224 + 32*i = 8192 + 32*(i+1) by omega]

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
