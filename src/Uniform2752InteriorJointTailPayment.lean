import Uniform2752InteriorJointTailLaw
import Uniform2752InteriorJointTailExact

/-! JointTailPayment2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
def sideSum (h : Nat) (xs : List Atom) (side : Nat → Bool) (price : Nat → Nat)
    (t : Bool) (k : Nat) :=
  ((xs.zipIdx k).map fun p =>
    if p.1.2.1 = h ∧ side p.2 = t then p.1.2.2 * price p.2 else 0).sum

theorem bothSides (h : Nat) (xs : List Atom) (side : Nat → Bool) (price : Nat → Nat)
    (k bound : Nat) (le : ∀ i, price i ≤ bound) :
    sideSum h xs side price false k + sideSum h xs side price true k ≤
      mass (counts h xs) 0 0 * bound := by
  induction xs generalizing k with
  | nil => simp [sideSum,mass,counts]
  | cons x xs ih =>
    have recLe := ih (k+1)
    have cur := Nat.mul_le_mul_left x.2.2 (le k)
    have hit1 : hit x.1.val 0 0 = 1 := by simp [hit]
    simp only [sideSum,mass,counts,List.zipIdx_cons,List.map_cons,List.sum_cons,hit1,Nat.one_mul] at recLe ⊢
    rw [Nat.add_mul]
    by_cases e : x.2.1 = h <;> cases side k <;> simp only [e,if_true,if_false,
      true_and,false_and,Bool.false_eq_true,Bool.true_eq_false,Nat.zero_mul] <;> omega

theorem payCombined (x y cap p m R v d mass0 H : Nat)
    (hd : d ∣ mass0) (le : x+y ≤ R*v*cap*p^m) :
    (x+y)*mass0*H ≤ cap*(mass0/d*v*H*p^m)*(R*d) := by
  refine Nat.le_trans (Nat.mul_le_mul_right H (Nat.mul_le_mul_right mass0 le)) ?_
  apply Nat.le_of_eq
  calc
    _ = R*v*cap*p^m*(mass0/d*d)*H := by rw [Nat.div_mul_cancel hd]
    _ = _ := by ac_rfl
#print axioms bothSides
#print axioms payCombined

open Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
def population (M : MaskIn) (b c m : Nat) :=
  (List.finRange (radix b)).flatMap fun a => block M (rankToken b a) 1 c m

theorem tailPayment (K : Consts) (T : TailIn) (M : MaskIn) (b c m h cap p : Nat)
    (hf : M.force ≤ 4) (hd : tailDiv K T c m (forced M) ∣ K.mass)
    (side : Nat → Bool) (price : Nat → Nat) (le : ∀ i, price i ≤ cap*p^m) :
    let sums := sideSum h (population M b c m) side price
    let d := tailDiv K T c m (forced M)
    let H := K.ratio^(h-T.l)
    let W := K.mass/d * (tailPoly M c m).getD h 0 * H
    (sums false 0 + sums true 0)*K.mass*H ≤
      cap*(W*p^m)*(radix b ^ (c+m+forced M+1)*d) := by
  intro sums d H W
  have e := bothSides h (population M b c m) side price 0 (cap*p^m) le
  unfold population at e
  rw [tailLaw M b c m h hf, ← Nat.mul_assoc _ cap (p^m)] at e
  exact payCombined _ _ cap p m _ _ _ _ H hd e

#print axioms tailPayment
end
end Uniform2752InteriorBandCore.Exact
