import SignLogRingCalls2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

def Fits (s : MachineState) (d : Nat) :=
  (s.getReg .x15 ++ (s.getReg .x14 ++ s.getReg .x13)).toNat < 2^121*d

theorem packedBound (x y z r : Word) (pos : r ≠ 0) :
    let q := rv64_remu z r
    ((q >>> (7 : Nat)) ++ ((((y <<< (7 : Nat)) >>> (7 : Nat)) |||
      (q <<< (57 : Nat))) ++ x)).toNat < 2^121*r.toNat := by
  intro q
  have nz : 0 < r.toNat := by
    by_contra h
    exact pos (BitVec.eq_of_toNat_eq (by change r.toNat = 0; omega))
  have bound : q.toNat < r.toNat := by
    rw [show q = rv64_remu z r from rfl,rv64_remu_toNat z r pos]
    exact Nat.mod_lt _ nz
  have mid : ((((y <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))).toNat =
      y.toNat % 2^57 + q.toNat%128 * 2^57 := by
    rw [BitVec.toNat_or,bv_shl_shr_toNat _ _ (by decide),BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,show q.toNat * 2^57 % 2^64 = q.toNat % 128 * 2^57 by omega,
      ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide))]
    rw [Nat.shiftLeft_eq]
  rw [BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (BitVec.isLt _),
    BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (BitVec.isLt _),
    mid,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem seedBound (s : MachineState) : Fits (readSeed.res.toState s) 131 := by
  unfold Fits
  rw [BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (BitVec.isLt _),
    show (readSeed.res.toState s).getReg .x15 = 0 from rfl]
  have bound := ((readSeed.res.toState s).getReg .x14 ++ (readSeed.res.toState s).getReg .x13).isLt
  change ((readSeed.res.toState s).getReg .x14 ++ (readSeed.res.toState s).getReg .x13).toNat + 0 * 2^128 < 2^121*131
  omega

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
