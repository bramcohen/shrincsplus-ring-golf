import Uniform2752Tree
namespace Uniform2752.Reuse.Tree
open ShrincsGolfCandidate.Match Uniform2752.Residues Uniform2752.Clash Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type} [Fintype Ω] {i : Fin 3} {a : Shape} {t x u : ℕ}

theorem Cert.bound (c : Cert i a t x u) {A : Type} {xs : Ω → List A}
    (r : Run Ω a xs) :
    pr (fun o => ¬valid t (xs o)) ≤ x * rate i + u * (1/2^96) := by
  induction r generalizing t x u with
  | leaf h =>
    cases c
    simp [pr,h]
  | @join a b l p A B L R j width w left right out agree il ir =>
    cases c with
    | @join _ _ _ _ _ x y u v k cl cr s =>
      have hl := il cl
      have hr := ir cr
      have hs := j.asJoin.bound.trans (j.cost.symm.le.trans (s l width j.hm))
      have hc := j.collision width
      have sub : ∀ o, ¬valid j.T (out o) →
          (¬valid j.n (L o) ∨ ¬valid j.n (R o)) ∨ (j.short o ∨ j.clash o) := by
        intro o h
        by_contra! g
        rw [agree o g.2.2] at h
        exact h (j.complete o (w.ready o g.1.1 g.1.2) g.2.2 g.2.1)
      refine (pr_mono sub).trans ((pr_or _ _).trans ?_)
      refine (add_le_add ((pr_or _ _).trans (add_le_add hl hr))
        ((pr_or _ _).trans (add_le_add hs hc))).trans ?_
      push_cast
      exact le_of_eq (by ring)

theorem Cert.price (c : Cert i a ((Uniform2752.JoinTails.widths i).get 0) x u)
    (hx : x ≤ 255) (hu : u ≤ 1024)
    {A : Type} {xs : Ω → List A} (r : Run Ω a xs) :
    pr (fun o => ¬valid ((Uniform2752.JoinTails.widths i).get 0) (xs o)) ≤
      (Uniform2753.CountScreen.Rates.loss (i.val+1) : ℝ) := by
  refine (c.bound r).trans ?_
  have hh : (x:ℝ) ≤ 255 := by exact_mod_cast hx
  have hk : (u:ℝ) ≤ 1024 := by exact_mod_cast hu
  unfold rate
  refine (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right hk (by positivity))).trans ?_
  fin_cases i <;> norm_num [Uniform2752.JoinTails.exponent, Uniform2753.CountScreen.Rates.loss]

/-- The numeric search bound of the level for a certified run (replaces the 2,753 `Cert.search`,
which built a `Search`). -/
theorem Cert.search_le (c : Cert i a ((Uniform2752.JoinTails.widths i).get 0) x u)
    (hx : x ≤ 255) (hu : u ≤ 1024) {A : Type} {xs : Ω → List A} (r : Run Ω a xs) {c0 : ℕ}
    (hc : c0 < Uniform2752.CountScreen.newCT (i.val + 1)) :
    let l := i.val + 1
    let ok := Uniform2752.CountScreen.selectedDraws (Uniform2752.CountScreen.layer l)
      (Uniform2752.CountScreen.newCT l) c0
    pr (fun o => ¬valid ((Uniform2752.JoinTails.widths i).get 0) (xs o)) +
      (Uniform2753.CountScreen.missFraction (Finset.range (2^144)) ok
        ((Uniform2752.JoinTails.widths i).get 0) : ℝ) +
      (Uniform2753.CountScreen.missFraction (Uniform2752.CountScreen.allDraws
        (Uniform2752.CountScreen.layer l) (Uniform2752.CountScreen.newCT l) c0) ok 14 : ℝ) ≤
        (((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
          2 ^ Uniform2753.CountScreen.Rates.bits l : ℚ) :=
  Uniform2752.Reuse.search_le_of_loss _ (c.price hx hu r) hc

#print axioms Uniform2752.Reuse.Tree.Cert.bound
#print axioms Uniform2752.Reuse.Tree.Cert.price
#print axioms Uniform2752.Reuse.Tree.Cert.search_le
end
end Uniform2752.Reuse.Tree
