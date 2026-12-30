import ReaderInstalledNode2752

/-! See ReaderInstalledProducer2752 §27. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open _root_.Alias29.U2752.Verifier
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (pairQuery)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)

theorem joinAt (a b : BitVec 64) (k : ℕ) (hk : k ≤ 64) (low : a.toNat < 2^k) :
    (a ||| (b <<< k)).toNat = a.toNat + b.toNat % 2^(64-k) * 2^k := by
  have p : (2 : ℕ)^64 = 2^(64-k) * 2^k := by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,p,Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift low]

theorem eightWords (w : ℕ → BitVec 64) :
    (mkQuery 1 le_rfl w).2.toNat =
      (w 0).toNat + (w 1).toNat*2^64 + (w 2).toNat*2^128 + (w 3).toNat*2^192 +
      (w 4).toNat*2^256 + (w 5).toNat*2^320 + (w 6).toNat*2^384 + (w 7).toNat*2^448 := by
  unfold mkQuery
  rw [BitVec.toNat_cast]
  change (packWords 8 w).toNat = _
  rw [packWords_toNat]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,
    Nat.mul_zero,pow_zero,Nat.mul_one]

theorem pairAmount (hd lane : BitVec 64) (x y : Unary.Node)
    (left : RootWords.Fits x) (right : RootWords.Fits y) :
    (pairQuery hd lane x y).2.toNat = hd.toNat + lane.toNat * 2^64 +
      RootWords.amount y * 2^254 + RootWords.amount x * 2^383 := by
  unfold RootWords.Fits at left right
  have first : (y.lo <<< (62 : ℕ)).toNat = y.lo.toNat % 4 * 2^62 := by
    simpa using joinAt 0 y.lo 62 (by decide) (by decide)
  have next (a b : BitVec 64) :
      ((a >>> (2 : ℕ)) ||| (b <<< (62 : ℕ))).toNat = a.toNat / 4 + b.toNat % 4 * 2^62 := by
    rw [joinAt (a >>> (2 : ℕ)) b 62 (by decide) (by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; omega),
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    <;> rfl
  have shared := joinAt ((y.mid >>> (2 : ℕ)) ||| (y.high <<< (62 : ℕ))) x.lo 63 (by decide)
    (by rw [next]; omega)
  have last (a b : BitVec 64) :
      ((a >>> (1 : ℕ)) ||| (b <<< (63 : ℕ))).toNat = a.toNat / 2 + b.toNat % 2 * 2^63 := by
    rw [joinAt (a >>> (1 : ℕ)) b 63 (by decide) (by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; omega),
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    <;> rfl
  rw [pairQuery,eightWords]
  simp only [RingPair.words,RingWalk.limb,BitVec.toNat_zero,first,shared,next,last,
    RootWords.amount]
  omega

theorem unaryAmount (hd lane : BitVec 64) (x : Unary.Node) (left : RootWords.Fits x) :
    (Unary.query hd lane x).2.toNat = hd.toNat + lane.toNat * 2^64 +
      RootWords.amount x * 2^383 := by
  let z : Unary.Node := ⟨0,0,0⟩
  have same : Unary.words hd lane x =
      RingPair.words hd lane (RingWalk.limb x) (RingWalk.limb z) := by
    funext i
    by_cases sm : i < 8
    · interval_cases i <;> simp [Unary.words,RingPair.words,RingWalk.limb,z]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ i by omega)
      rw [Nat.add_comm] <;> rfl
  rw [Unary.query,same]
  change (pairQuery hd lane x z).2.toNat = _
  rw [pairAmount hd lane x z left (by change 0 < (2 : ℕ); decide),show RootWords.amount z = 0 by rfl,
    Nat.zero_mul,Nat.add_zero]

#print axioms joinAt
#print axioms eightWords
#print axioms pairAmount
#print axioms unaryAmount
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
