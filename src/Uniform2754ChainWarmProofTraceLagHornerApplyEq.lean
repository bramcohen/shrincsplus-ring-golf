import Uniform2754ChainWarmProofTraceLagHornerApply
import Uniform2754ChainWarmProofTraceLagHornerFinal
namespace WarmCore.Intake.Light.Lag.Horner
open Uniform2754.Small.Packed Finset
set_option maxHeartbeats 620000
set_option maxRecDepth 4500

theorem lane_limb (q cap count a h k t p : ℕ) (Z : Schedule) (hp : p≤q) :
    (lane q cap count a h k t Z >>> (width*p)) % (1 <<< width) =
      limb radix (row (Z k) t h) (address q (cap-k) p (count-k-t) (count-k-t+(a-h))) := by
  let b := count-k-t
  let j := b+(cap-k+1)*(b+(a-h))
  let W := row (Z k) t h
  let D := W / radix^((q+1)*j)
  have pow : radix^(q+1) = 1 <<< step q := by rw [powStride,Nat.shiftLeft_eq,one_mul]
  have z : lane q cap count a h k t Z = D % radix^(q+1) := by
    rw [lane,pow]
    dsimp only [D,radix,W,row,j,b,step]
    rw [Nat.shiftRight_eq_div_pow,←pow_mul,Nat.mul_assoc]
  have e : D % radix^(q+1) % radix^(q+1) = D % radix^(q+1) := Nat.mod_mod _ _
  rw [z,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul 2 width p]
  change limb radix (D % radix^(q+1)) p = _
  rw [modLimb e (show p<q+1 by omega)]
  unfold D limb address
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_comm _ p]
  all_goals rfl

theorem action (q cap count a h p : ℕ) (F : ℕ → ℕ → ℕ) (Z : Schedule) (hp : p≤q) :
    applyPrices q cap count a h p F Z =
      ∑ k ∈ range (count+1),∑ t ∈ range (count-k+1),
        F (count-k) t * limb radix (row (Z k) t h)
          (address q (cap-k) p (count-k-t) (count-k-t+(a-h))) := by
  have acc (f : ℕ → ℕ) (n : ℕ) : Token.accumulate f n = ∑ i ∈ range n,f i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Token.accumulate,ih,sum_range_succ]
  simp only [applyPrices,acc,lane_limb _ _ _ _ _ _ _ _ _ hp]

#print axioms action
