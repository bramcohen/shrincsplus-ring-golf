import Uniform2754ChainWarmProofTraceLagHornerPromote
namespace WarmCore.Intake.Light.Lag.Horner.Choice
set_option maxHeartbeats 600000
variable {R : Type} [CommSemiring R]

theorem complete (A U V W S T : R) (g G u c m : ℕ) (hg : G≤g)
    (wh : Weak U V W S) (sh : Strong U V W T) :
    Below (bill A U V W g G u c m)
      (W^G*V^(g-G)*(U+A)^u*(V+A*S)^c*(W+A*T)^m) := by
  induction m with
  | succ m ih =>
    rw [pow_succ (W+A*T),←mul_assoc]
    exact trans (addStrong A U V W T g G u c m hg sh) (mul ih _)
  | zero =>
    rw [pow_zero,mul_one]
    induction c with
    | zero => rw [initial _ _ _ _ _ _ _ hg,pow_zero,mul_one];exact refl _
    | succ c ih =>
      rw [pow_succ (V+A*S),←mul_assoc]
      exact trans (addWeak A U V W S g G u c hg wh) (mul ih _)

#print axioms complete

def cost (U V W : R) (rich : Bool) (g G u c m j : ℕ) :=
  let N := g+(u+c+m-j)
  let o := min N (if rich then g+(c+m) else g)
  old U V W N o (min o (if rich then G+m else G))

theorem estimate (A U V W S T : R) (rich : Bool) (g G u c m : ℕ) (hg : G≤g)
    (wh : Weak U V W S) (sh : Strong U V W T) :
    Below (choices (u+c+m) A (cost U V W rich g G u c m))
      (W^G*V^(g-G)*(U+A)^u*
        (if rich then V+A*S else U+A)^c*
        (if rich then W+A*T else U+A)^m) := by
  cases rich
  · have h : cost U V W false g G u c m = stock U V W g G (u+c+m) 0 0 := by
      funext j
      simp only [cost,stock,Bool.false_eq_true,if_false,Nat.add_zero]
      rw [show min (min (g+(u+c+m-j)) g) G = min (g+(u+c+m-j)) G by omega]
    rw [h]
    change Below (bill A U V W g G (u+c+m) 0 0) _
    rw [initial _ _ _ _ _ _ _ hg,pow_add,pow_add]
    exact ⟨0,by simp [mul_assoc]⟩
  · have h : cost U V W true g G u c m = stock U V W g G u c m := by
      funext j
      simp only [cost,stock,if_true,←Nat.add_assoc]
      rw [show min (min (g+(u+c+m-j)) (g+c+m)) (G+m) =
            min (g+(u+c+m-j)) (G+m) by omega]
    rw [h]
    exact complete A U V W S T g G u c m hg wh sh

#print axioms estimate
