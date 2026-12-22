import Uniform2754LightCost

/-! UNTESTED. Keep the zero test outside each expensive lookup.
At saturation all four tags have the same continuation price. -/
namespace Uniform2754.LightCost

def sparseBill (q n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat)
    (s hb t : Nat) :=
  sumTo (fun e =>
    let m := M (e + (q+1)*(n-e))
    if m = 0 then 0 else m * W e (n-e) s hb t) (n+1)

theorem sparseBill_eq (q n : Nat) (M : Nat → Nat)
    (W : Nat → Nat → Nat → Nat → Nat → Nat) (s hb t : Nat) :
    sparseBill q n M W s hb t = billN q n M W s hb t := by
  unfold sparseBill billN
  apply congrArg (fun f => sumTo f (n+1))
  funext e
  dsimp only
  split
  · rename_i h
    rw [h, Nat.zero_mul]
  · rfl

def hitCost (sat : Bool) (B F : Nat → Nat) :=
  if sat then
    let v := sumTo B 4
    if v = 0 then 0 else v * F 0
  else sumTo (fun t => if B t = 0 then 0 else B t * F t) 4

theorem hitCost_eq (sat : Bool) (B F : Nat → Nat) :
    hitCost sat B F = sumTo (fun t => B t * F (if sat then 0 else t)) 4 := by
  cases sat
  · simp only [hitCost, Bool.false_eq_true, if_false]
    apply congrArg (fun f => sumTo f 4)
    funext t
    split
    · rename_i h
      rw [h, Nat.zero_mul]
    · rfl
  · have dist (n : Nat) : sumTo B n * F 0 = sumTo (fun t => B t * F 0) n := by
      induction n with
      | zero => simp only [sumTo, Nat.zero_mul]
      | succ n ih => rw [sumTo, Nat.add_mul, ih, sumTo]
    simp only [hitCost, if_true]
    rw [← dist]
    split
    · rename_i h
      rw [h, Nat.zero_mul]
    · rfl

#print axioms sparseBill_eq
#print axioms hitCost_eq
end Uniform2754.LightCost
