import SignLogCapLowerRoute2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth)
open Uniform2752.Digest (Place)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem mask_zero (f i : ℕ) : f &&& 2 ^ i = 0 ↔ f.testBit i = false := by
  constructor
  · intro h
    have e := congrArg (fun n : ℕ => n.testBit i) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases e : i = a
    · subst a
      simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,e]

theorem direction (p : Place) (l : Layer) {n : ℕ} (le : n ≤ depth p l) :
    Lower.bit (lower l) (row p l) n = 0 ↔ (route p l / 2^n)%2 = 0 := by
  have bounds := route_limits p l
  have hi : route p l < 2^64 :=
    bounds.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have power : 2^n < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : (Lower.bit (lower l) (row p l) n).toNat = route p l &&& 2^n := by
    unfold route at hi ⊢
    rw [Lower.bit,HT3.word,HT3.word,BitVec.toNat_and,bv_ofNat_toNat_of_lt hi,
      bv_ofNat_toNat_of_lt power]
  have same : Lower.bit (lower l) (row p l) n = 0 ↔ route p l &&& 2^n = 0 :=
    ⟨fun h => e.symm.trans (by rw [h]; rfl),
      fun h => BitVec.eq_of_toNat_eq (e.trans h)⟩
  rw [same,mask_zero,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
  omega

#print axioms direction
end Alias29.U2752.LogHeap.Meter
