import Uniform2752NonceBuilderCoefficients
import SignLogRetainedChain2752

/-! The specific live node before the first turn. See ReaderBuilderStart2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (Chain chains PacketExit Body)
open LeafMark (live)
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem chainStart {l : Layer} {h : Hash} {flag : Word}
    {n d f coeff : ℕ} {s t : MachineState} {co : List ℕ}
    (q : Chain l h flag n d s t) (hd : d < chains l)
    (cs : LeafPoly.Coefficients s n coeff) (same : coefsOf n coeff = co)
    (ix : s.getReg .x27 = BitVec.ofNat 64 (f%12))
    (digit : s.getReg .x9 = BitVec.ofNat 64 d) :
    ∃ v, PacketExit l s v ∧ Body l h flag d v t ∧ live v (startOf co f d) := by
  obtain ⟨v,_,_,pack,val,body⟩ := q.setup
  have point : LeafPoly.evalPoint s = BitVec.ofNat 64 (22*(f%12)+d+1) := by
    rw [LeafPoly.evalPoint,ix,digit,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl
  have hx : 22*(f%12)+d+1 < 2^32 := by have := LowerLeaf.max_chains l; omega
  have lt := polyAt_lt (22*(f%12)+d+1) co
  have eq : LeafPoly.value (LeafPoly.acc v) = polyAt (22*(f%12)+d+1) co := by
    rw [val,point,LeafPoly.horner_exact _ hx _ _ cs,same,
      LeafPoly.value_encode (lt.trans (by decide : P_F < 2^192))]
  have small : LeafPoly.value (LeafPoly.acc v) < 2^129 := by
    rw [eq]
    exact lt.trans (by decide)
  refine ⟨v,pack,body,?_,?_⟩
  · unfold LeafPoly.value LeafPoly.acc at small
    omega
  · change (BitVec.ofNat 129 (polyAt (22*(f%12)+d+1) co)).toNat = _
    rw [← eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    unfold LeafPoly.value LeafPoly.acc
    omega

#print axioms chainStart
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
