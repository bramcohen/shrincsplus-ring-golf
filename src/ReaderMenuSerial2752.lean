import ReaderOwnerChain2752

/-! See ReaderMenuSerial2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Alias29.U2752.Verifier.Forward (seed route direction column sibling address rowCap)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable (A : Accepted) (D : Alias29.U2752.Verifier.RingWalk.Inputs)

theorem halfBases :
    let o := seed A
    let i := direction (route A) 0
    Alias29.U2752.Verifier.RingWalk.ownBase A 0 = BitVec.ofNat 64 (Alias29.U2752.Signer.MenuMiss.parent o i) ∧
    Alias29.U2752.Verifier.RingWalk.otherBase A 0 = BitVec.ofNat 64 (Alias29.U2752.Signer.MenuMiss.parent o (1-i)) := by
  have := Alias29.U2752.Verifier.Forward.seed_small A
  have dir := Alias29.U2752.Verifier.Forward.direction_lt (route A) 0
  dsimp only [Alias29.U2752.Verifier.RingWalk.ownBase,Alias29.U2752.Verifier.RingWalk.otherBase,address,column,sibling,Alias29.U2752.Signer.MenuMiss.parent]
  constructor <;> apply congrArg (BitVec.ofNat 64) <;> omega

theorem quarterBases :
    let o := seed A
    let i := direction (route A) 0
    let j := direction (route A) 1
    Alias29.U2752.Verifier.RingWalk.ownBase A 1 = BitVec.ofNat 64 (Alias29.U2752.Signer.MenuMiss.serial o i j) ∧
    Alias29.U2752.Verifier.RingWalk.otherBase A 1 = BitVec.ofNat 64 (Alias29.U2752.Signer.MenuMiss.serial o i (1-j)) := by
  have := Alias29.U2752.Verifier.Forward.seed_small A
  have dir := Alias29.U2752.Verifier.Forward.direction_lt (route A) 0
  have dir' := Alias29.U2752.Verifier.Forward.direction_lt (route A) 1
  dsimp only [Alias29.U2752.Verifier.RingWalk.ownBase,Alias29.U2752.Verifier.RingWalk.otherBase,address,column,sibling,Alias29.U2752.Signer.MenuMiss.serial]
  constructor <;> apply congrArg (BitVec.ofNat 64) <;> omega

theorem menuCap {j : ℕ} (hj : j < 2) : rowCap j = 7 := by
  interval_cases j <;> rfl

theorem menuDigit {j : ℕ} (hj : j < 2) : Alias29.U2752.Verifier.Forward.value A j ≤ 7 := by
  rw [← menuCap hj]
  unfold Alias29.U2752.Verifier.Forward.value
  exact Alias29.U2752.Verifier.Forward.digit_le _ _ (by omega)

theorem halfTag : Alias29.U2752.Verifier.RingWalk.serial A D 0 =
    Alias29.U2752.Signer.MenuChain.pairTag (Alias29.U2752.Signer.MenuMiss.parent (seed A) (direction (route A) 0)) 0 := by
  simp only [Alias29.U2752.Verifier.RingWalk.serial,if_neg (by decide : (0 : ℕ) ≠ 1)]
  rw [(halfBases A).1,
    Alias29.U2752.Verifier.Unary.tag,menuCap (by decide : 0 < 2),← BitVec.ofNat_add]
  rfl

theorem addNonce {B n : ℕ} (small : B + 1792 < 2^32) (hn : n < 5) :
    (Alias29.U2752.Verifier.Unary.tag (BitVec.ofNat 64 B) 7 ||| (BitVec.ofNat 64 n <<< (32 : ℕ))) =
      Alias29.U2752.Signer.MenuChain.pairTag B n := by
  have low : (Alias29.U2752.Verifier.Unary.tag (BitVec.ofNat 64 B) 7).toNat = B+1792 := by
    rw [Alias29.U2752.Verifier.Unary.tag,← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  have high : (BitVec.ofNat 64 n <<< (32 : ℕ)).toNat = n <<< 32 := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm,BitVec.toNat_or,low,high,← Nat.shiftLeft_add_eq_or_of_lt small,
    Nat.shiftLeft_eq,Alias29.U2752.Signer.MenuChain.pairTag,Alias29.U2752.Signer.MenuChain.w,BitVec.toNat_ofNat]
  omega

theorem quarterTag {n : ℕ} (hn : n < 5) (nonce : D.nonce = BitVec.ofNat 64 n <<< (32 : ℕ)) :
    Alias29.U2752.Verifier.RingWalk.serial A D 1 = Alias29.U2752.Signer.MenuChain.pairTag
      (Alias29.U2752.Signer.MenuMiss.serial (seed A) (direction (route A) 0) (direction (route A) 1)) n := by
  simp only [Alias29.U2752.Verifier.RingWalk.serial,if_pos rfl]
  rw [(quarterBases A).1,menuCap (by decide : 1 < 2),nonce]
  refine addNonce ?_ hn
  have := Alias29.U2752.Verifier.Forward.seed_small A
  have dir := Alias29.U2752.Verifier.Forward.direction_lt (route A) 0
  have dir' := Alias29.U2752.Verifier.Forward.direction_lt (route A) 1
  unfold Alias29.U2752.Signer.MenuMiss.serial
  omega

#print axioms halfBases
#print axioms quarterBases
#print axioms menuCap
#print axioms menuDigit
#print axioms halfTag
#print axioms addNonce
#print axioms quarterTag
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
