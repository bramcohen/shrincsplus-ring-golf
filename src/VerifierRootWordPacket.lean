import VerifierOwnerRoute

/-! Relate the eight little-endian request words to the single
512-bit owner packet, including both high bits in the header. -/
namespace Alias29.U2752.Verifier.RootWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word packWords packWords_toNat)
open Uniform2754.Calls.Wire (hi lo)
open RingSibling (ofField)

abbrev Payload := Uniform2754.Calls.Wire.Root

def word (r : Payload) := OwnerRoot.words (OwnerRoot.index r) (ofField r.x.val) (ofField r.y.val)

theorem read (r : Payload) (i : Nat) (bound : i < 8) :
    unpackWord (OwnerRoot.request r).2 i = word r i :=
  query_word 1 le_rfl (word r) bound

private theorem eight (w : Nat → Word) :
    (packWords 8 w).toNat =
      (w 0).toNat + (w 1).toNat*2^64 + (w 2).toNat*2^128 + (w 3).toNat*2^192 +
      (w 4).toNat*2^256 + (w 5).toNat*2^320 + (w 6).toNat*2^384 + (w 7).toNat*2^448 := by
  rw [packWords_toNat]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,
    Nat.mul_zero,pow_zero,Nat.mul_one]

private theorem pair (x : Uniform2754.Calls.Wire.Label) :
    (ofField x.val).lo.toNat + (ofField x.val).mid.toNat * 2^64 = (lo x).val := by
  simp only [ofField,BitVec.toNat_ofNat,lo]
  omega

set_option exponentiation.threshold 512 in
theorem packet_value (r : Payload) : (OwnerRoot.request r).2.toNat = r.packet := by
  change (mkQuery 1 le_rfl (word r)).2.toNat = _
  unfold mkQuery
  rw [BitVec.toNat_cast]
  change (packWords 8 (word r)).toNat = _
  rw [eight]
  have h0 : (word r 0).toNat = 5*2^8 + (hi r.x).val*2^40 + (hi r.y).val*2^41 :=
    OwnerRoot.header_value r
  have h1 : (word r 1).toNat = r.p.val + r.owner.val*2^48 := OwnerRoot.index_value r
  have x : (word r 2).toNat + (word r 3).toNat*2^64 = (lo r.x).val := pair r.x
  have y : (word r 4).toNat + (word r 5).toNat*2^64 = (lo r.y).val := pair r.y
  rw [h0,h1,show (word r 6).toNat = 0 from rfl,show (word r 7).toNat = 0 from rfl,
    Uniform2754.Calls.Wire.Root.packet,← x,← y]
  ring

/-- Read back the actual request buffer before the ECALL. -/
theorem memory {s t : MachineState} {r : Payload} (c : OwnerRoot.Request s t)
    (m : OwnerRoot.Matches s r) (j : Nat) (hj : j < 8) :
    t.getMem (4096 + BitVec.ofNat 64 (8*j)) = word r j := by
  let w := fun i => t.getMem (4096 + BitVec.ofNat 64 (8*i))
  have eq := hashInput_eq_mkQuery t 4096 1 le_rfl w c.src c.len
    (by decide) (by decide) (fun _ _ => rfl)
  have same : mkQuery 1 le_rfl w = OwnerRoot.request r := eq.symm.trans (c.typed m)
  exact ((query_word 1 le_rfl w hj).symm.trans
    (congrArg (fun q : Query => unpackWord q.2 j) same)).trans (read r j hj)

end Alias29.U2752.Verifier.RootWords
