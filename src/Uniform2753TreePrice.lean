import Uniform2753Tree
namespace Uniform2753.Bridge.Tree
open ShrincsGolfCandidate.Match Uniform2753.Residues Finset
open scoped Classical
noncomputable section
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

theorem Cert.price (c : Cert i a (offers (i.val+1)) x u) (hx : x ≤ 255) (hu : u ≤ 1024)
    {A : Type} {xs : Ω → List A} (r : Run Ω a xs) :
    pr (fun o => ¬valid (offers (i.val+1)) (xs o)) ≤ (loss (i.val+1) : ℝ) := by
  refine (c.bound r).trans ?_
  have hh : (x:ℝ) ≤ 255 := by exact_mod_cast hx
  have hk : (u:ℝ) ≤ 1024 := by exact_mod_cast hu
  unfold rate
  refine (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right hk (by positivity))).trans ?_
  fin_cases i <;> norm_num [exponent,loss,Alt131.ER]

def Cert.search (c : Cert i a (offers (i.val+1)) x u) (hx : x ≤ 255) (hu : u ≤ 1024)
    {A : Type} {xs : Ω → List A} (r : Run Ω a xs) (e : Ranks (i.val+1)) :
    Search (i.val+1) Ω A where
  r := e
  unavailable o := ¬valid (offers (i.val+1)) (xs o)
  list := xs
  shortage := c.price hx hu r
  distinct _ h := (not_not.mp h).1
  length _ h := (not_not.mp h).2
#print axioms Cert.search
end
end Uniform2753.Bridge.Tree
