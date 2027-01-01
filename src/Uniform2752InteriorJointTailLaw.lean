import Uniform2752InteriorJointSupportedRuns
import Uniform2752InteriorJointPolyRead

/-! JointTailLaw2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
open Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
def startPoly (M : MaskIn) :=
  if M.force ≠ 0 then step [1] (16-2*2^(M.force-1)) (2*2^(M.force-1)) else [1]
def tailPoly (M : MaskIn) (c m : Nat) :=
  repeated (xRun M.support 4) (zRun M.support 4) m (repeated 15 1 c (startPoly M))

private theorem startValue (M : MaskIn) (b : Nat) (a : Fin (radix b)) (B : Nat)
    (hf : M.force ≤ 4) :
    evalAt B 0 (rankToken b a M.force) ^ forced M =
      radix b ^ forced M * poly B (startPoly M) := by
  rw [evToken b a B _ hf]
  unfold forced startPoly
  split
  · rename_i h
    have e : 2^M.force = 2*2^(M.force-1) := by
      rw [← Nat.pow_succ', show (M.force-1).succ = M.force by omega]
    rw [e]
    simp [step,poly,Nat.mul_comm]
  · simp [poly]

private theorem blockValue (M : MaskIn) (b : Nat) (a : Fin (radix b)) (c m B : Nat)
    (hf : M.force ≤ 4) :
    evalAt B 0 (block M (rankToken b a) 1 c m) =
      radix b ^ (c+m+forced M) * poly B (tailPoly M c m) := by
  have one : evalAt B 0 [(15,0,1)] = 1 := by simp [evalAt,mass,emit,hit]
  have ent : evalAt B 0 (rankToken b a 0) = (15+B)*radix b := by
    rw [evToken b a B 0 (by decide)]
    simp
  simp only [block,crossEval,copiesEval _ _ 0 _ (by decide),one,
    startValue M b a B hf,ent,runs,tailPoly,repeatedValue,Nat.one_mul]
  rw [Nat.mul_pow (15+B),Nat.mul_pow (xRun M.support 4 + zRun M.support 4 * B),
    Nat.pow_add,Nat.pow_add]
  ac_rfl
theorem tailLaw (M : MaskIn) (b c m h : Nat) (hf : M.force ≤ 4) :
    mass (counts h ((List.finRange (radix b)).flatMap fun a =>
      block M (rankToken b a) 1 c m)) 0 0 =
      radix b ^ (c+m+forced M+1) * (tailPoly M c m).getD h 0 := by
  apply polyRead
  intro B
  have aux (l : List (Fin (radix b))) :
      evalAt B 0 (l.flatMap fun a => block M (rankToken b a) 1 c m) =
        l.length * (radix b ^ (c+m+forced M) * poly B (tailPoly M c m)) := by
    induction l with
    | nil => simp [evalAt,mass,emit]
    | cons a l ih =>
      have add (x y : List Atom) : evalAt B 0 (x ++ y) = evalAt B 0 x + evalAt B 0 y :=
        by simp [evalAt,mass,emit]
      rw [List.flatMap_cons,add,ih,blockValue M b a c m B hf,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [aux,List.length_finRange,Nat.pow_succ']
  ac_rfl
#print axioms tailLaw
end
end Uniform2752InteriorBandCore.Exact
