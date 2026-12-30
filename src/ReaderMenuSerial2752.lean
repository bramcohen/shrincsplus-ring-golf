import ReaderOwnerChain2752

/-! See ReaderMenuSerial2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Verifier (Forward Unary RingWalk)
open Forward (seed route direction column sibling address rowCap)
open Signer (MenuMiss MenuChain)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable (A : Accepted) (D : RingWalk.Inputs)

theorem halfBases :
    let o := seed A
    let i := direction (route A) 0
    RingWalk.ownBase A 0 = BitVec.ofNat 64 (MenuMiss.parent o i) ∧
    RingWalk.otherBase A 0 = BitVec.ofNat 64 (MenuMiss.parent o (1-i)) := by
  have := Forward.seed_small A
  have dir := Forward.direction_lt (route A) 0
  dsimp only [RingWalk.ownBase,RingWalk.otherBase,address,column,sibling,MenuMiss.parent]
  constructor <;> apply congrArg (BitVec.ofNat 64) <;> omega

theorem quarterBases :
    let o := seed A
    let i := direction (route A) 0
    let j := direction (route A) 1
    RingWalk.ownBase A 1 = BitVec.ofNat 64 (MenuMiss.serial o i j) ∧
    RingWalk.otherBase A 1 = BitVec.ofNat 64 (MenuMiss.serial o i (1-j)) := by
  have := Forward.seed_small A
  have dir := Forward.direction_lt (route A) 0
  have dir' := Forward.direction_lt (route A) 1
  dsimp only [RingWalk.ownBase,RingWalk.otherBase,address,column,sibling,MenuMiss.serial]
  constructor <;> apply congrArg (BitVec.ofNat 64) <;> omega

theorem menuCap {j : ℕ} (hj : j < 2) : rowCap j = 7 := by
  interval_cases j <;> rfl

theorem menuDigit {j : ℕ} (hj : j < 2) : Forward.value A j ≤ 7 := by
  rw [← menuCap hj]
  unfold Forward.value
  exact Forward.digit_le _ _ (by omega)

theorem halfTag : RingWalk.serial A D 0 =
    MenuChain.pairTag (MenuMiss.parent (seed A) (direction (route A) 0)) 0 := by
  simp only [RingWalk.serial,if_neg (by decide : (0 : ℕ) ≠ 1)]
  rw [(halfBases A).1,
    Unary.tag,menuCap (by decide : 0 < 2),← BitVec.ofNat_add]
  rfl

theorem addNonce {B n : ℕ} (small : B + 1792 < 2^32) (hn : n < 5) :
    (Unary.tag (BitVec.ofNat 64 B) 7 ||| (BitVec.ofNat 64 n <<< (32 : ℕ))) =
      MenuChain.pairTag B n := by
  have low : (Unary.tag (BitVec.ofNat 64 B) 7).toNat = B+1792 := by
    rw [Unary.tag,← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  have high : (BitVec.ofNat 64 n <<< (32 : ℕ)).toNat = n <<< 32 := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm,BitVec.toNat_or,low,high,← Nat.shiftLeft_add_eq_or_of_lt small,
    Nat.shiftLeft_eq,MenuChain.pairTag,MenuChain.w,BitVec.toNat_ofNat]
  omega

theorem quarterTag {n : ℕ} (hn : n < 5) (nonce : D.nonce = BitVec.ofNat 64 n <<< (32 : ℕ)) :
    RingWalk.serial A D 1 = MenuChain.pairTag
      (MenuMiss.serial (seed A) (direction (route A) 0) (direction (route A) 1)) n := by
  simp only [RingWalk.serial,if_pos rfl]
  rw [(quarterBases A).1,menuCap (by decide : 1 < 2),nonce]
  refine addNonce ?_ hn
  have := Forward.seed_small A
  have dir := Forward.direction_lt (route A) 0
  have dir' := Forward.direction_lt (route A) 1
  unfold MenuMiss.serial
  omega

#print axioms halfBases
#print axioms quarterBases
#print axioms menuCap
#print axioms menuDigit
#print axioms halfTag
#print axioms addNonce
#print axioms quarterTag
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
