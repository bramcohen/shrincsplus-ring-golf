import Uniform2754LightSumSupport
import Uniform2754LightSixSplit
import Uniform2754LightSparseState

/-! UNTESTED. The stage-one amount over its sparse support. If every cell outside `y = z = b = t = 0` vanishes
(`sixAmount_sparse`) the seven nested sums of `sixAmount` collapse to the three sums over `k`, `x`, `a` of the single
`y = z = b = t = 0` term. `sixAmount_ord_sparse` applies this to the ordinary part of `sixAmount_split`: a sparse ordinary
row `ord` (as `Setup.state 0` is, by `state_zero_sparse`) contributes only `ord k x 0 0 a 0 0 * fee k x 0 0 a 0 0`, and
`sixAmount_stage_one` adds back the shared wild summand. `state_zero_ord_sparse` is the sparsity hypothesis for
`ord := Setup.state 0`. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

theorem sumTo_ext (f g : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = g j) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun j hj => h j (by omega)), h n (Nat.lt_succ_self n)]

theorem sumTo_all_zero (f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = 0) : sumTo f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, ih (fun j hj => h j (by omega)), h n (Nat.lt_succ_self n)]

theorem sumTo_first (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) (h : ∀ j, 1 ≤ j → j < n → f j = 0) :
    sumTo f n = f 0 := by
  rw [sumTo_trunc f 1 n hn h]
  show sumTo f 0 + f 0 = f 0
  rw [sumTo_zero, Nat.zero_add]

theorem sixAmount_sparse (q : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hz : ∀ k x y z a b t, (y ≠ 0 ∨ z ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) → sixTerm ord wild fee k x y z a b t = 0) :
    sixAmount q ord wild fee =
      sumTo (fun k => sumTo (fun x => sumTo (fun a => sixTerm ord wild fee k x 0 0 a 0 0)
        (if x == 0 then 1 else 2)) (q+1-k)) (q+1) := by
  unfold sixAmount
  apply sumTo_ext
  intro k hk
  apply sumTo_ext
  intro x hx
  refine Eq.trans (sumTo_first _ _ (by omega) ?_) ?_
  · intro y hy hyn
    apply sumTo_all_zero; intro z _
    apply sumTo_all_zero; intro a _
    apply sumTo_all_zero; intro b _
    apply sumTo_all_zero; intro t _
    exact hz _ _ _ _ _ _ _ (Or.inl (by omega))
  · refine Eq.trans (sumTo_first _ _ (by omega) ?_) ?_
    · intro z hz1 hzn
      apply sumTo_all_zero; intro a _
      apply sumTo_all_zero; intro b _
      apply sumTo_all_zero; intro t _
      exact hz _ _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
    · apply sumTo_ext
      intro a ha
      refine Eq.trans (sumTo_first _ _ (by decide) ?_) ?_
      · intro b hb1 hbn
        apply sumTo_all_zero; intro t _
        exact hz _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by omega))))
      · exact sumTo_first _ _ (by decide)
          (fun t ht1 htn => hz _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (by omega)))))

theorem sixAmount_ord_sparse (q : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (ho : ∀ k x y z a b t, (y ≠ 0 ∨ z ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) → ord k x y z a b t = 0) :
    sixAmount q ord (fun _ => 0) fee =
      sumTo (fun k => sumTo (fun x => sumTo (fun a => ord k x 0 0 a 0 0 * fee k x 0 0 a 0 0)
        (if x == 0 then 1 else 2)) (q+1-k)) (q+1) := by
  rw [sixAmount_sparse q ord (fun _ => 0) fee (fun k x y z a b t h => by
    rw [sixTerm_eq, ho k x y z a b t h]; simp)]
  apply sumTo_ext; intro k _
  apply sumTo_ext; intro x _
  apply sumTo_ext; intro a _
  rw [sixTerm_eq]
  simp

theorem sixAmount_stage_one (q : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (ho : ∀ k x y z a b t, (y ≠ 0 ∨ z ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) → ord k x y z a b t = 0) :
    sixAmount q ord wild fee =
      sumTo (fun k => sumTo (fun x => sumTo (fun a => ord k x 0 0 a 0 0 * fee k x 0 0 a 0 0)
        (if x == 0 then 1 else 2)) (q+1-k)) (q+1) +
      sixAmount q (fun _ _ _ _ _ _ _ => 0) wild fee := by
  rw [sixAmount_split q ord wild fee, sixAmount_ord_sparse q ord fee ho]

theorem state_zero_ord_sparse (s : WarmCore.Intake.Light.Setup) :
    ∀ k x y z a b t, (y ≠ 0 ∨ z ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) → s.state 0 k x y z a b t = 0 := by
  intro k x y z a b t h
  apply WarmCore.Intake.Light.Setup.state_zero_sparse
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

#print axioms sixAmount_sparse
#print axioms sixAmount_stage_one
#print axioms state_zero_ord_sparse
end Uniform2754.LightSixAmount
