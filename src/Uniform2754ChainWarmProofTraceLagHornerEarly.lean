import Uniform2754ChainWarmProofTraceLagHornerLate
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem flagged_const {g G t : ℕ} {R : Type} [CommSemiring R] (r : R) (f : ℕ → ℕ → R) :
    flagged g G t (fun a b => f a b*r) = flagged g G t f * r := by
  simp only [flagged,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> ring

theorem early_eq (x y q k i g c F G C t b h a d : ℕ)
    (hf : F ≤ i) (hg : G ≤ g) (hc : C ≤ c) (hn : t+b<26) (hQ : k+i+g+c≤q) :
    earlyPack x y q d (k+(t+b)) (h+a) h (fun _ v => if t=v then 1 else 0)
      ⟨k,i,g,c,F,G,C⟩ =
      fixedState (1+x) (1+2*x) (1+4*x) (y+2*x) (y+4*x) (decide (d≤1))
        b a i F h g G t (q-k-i-g-c) (c-C) C := by
  simp only [earlyPack,Nat.add_sub_cancel_left,if_pos (show k≤k+(t+b) ∧ t+b<26 by omega)]
  let R := q-(k+i+g+c)
  let f := fun v u j z => latePack x y q (k+(t+b)) i (g-v) (c-j) F (G-u) (C-z) (h+a) h d
  have hs : (fun v u j z => (if t=v then 1 else 0)*f v u j z) =
      (fun v u j z => if v=t then f v u j z else 0) := by
    funext v u j z
    by_cases e : v=t
    · simp [e]
    · simp [e,Ne.symm e]
  change route g c G C R (t+b) (fun v u j z => (if t=v then 1 else 0)*f v u j z) = _
  rw [hs,isolate,fixedState,flagged_const]
  unfold flagged
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v hv
  have hv' := mem_range.mp hv
  dsimp only
  split
  · next hvt =>
    conv_rhs => rw [mul_left_comm]
    simp only [Nat.cast_id]
    apply congrArg (fun x => (G.choose v*4^v*((g-G).choose (t-v)*2^(t-v)))*x)
    rw [fixedEarly,show q-k-i-g-c=R by unfold R;omega,filter_scale]
    apply filter_congr
    intro z hz w hw hb hr
    unfold f
    rw [show c-(z+w)=(c-C-w)+(C-z) by omega,
        late_eq x y q (k+(t+b)) i (g-t) F (G-v) (R-(b-(z+w))) (c-C-w) (C-z) h a d
          hf (by omega) (by unfold R;omega),flagged_const]
    all_goals rfl
  · rw [mul_zero]

#print axioms early_eq
