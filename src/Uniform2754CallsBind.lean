import Alias29PortProb

/-! Compose reads of disjoint address families in a single uniform table.
The second reader may depend on the entire first result. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 230000

variable {K V A B : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Fintype A] [Fintype B]

structure Reader (K V A : Type) [Fintype K] [DecidableEq K] [Fintype V] [Fintype A]
    (D : K → Prop) where
  get : (K → V) → A
  localRead : ∀ h g, (∀ k, D k → h k = g k) → get h = get g
  law : ∀ F : A → ℝ, (𝔼 h, F (get h)) = 𝔼 a, F a

namespace Reader
private def exchange (D : K → Prop) : ((K → V) × (K → V)) ≃ ((K → V) × (K → V)) where
  toFun p := (fun k => if D k then p.1 k else p.2 k, fun k => if D k then p.2 k else p.1 k)
  invFun p := (fun k => if D k then p.1 k else p.2 k, fun k => if D k then p.2 k else p.1 k)
  left_inv := by intro p; apply Prod.ext <;> funext k <;> by_cases h : D k <;> simp [h]
  right_inv := by intro p; apply Prod.ext <;> funext k <;> by_cases h : D k <;> simp [h]

variable {D E : K → Prop} (x : Reader K V A D) (y : A → Reader K V B E)
    (sep : ∀ k, D k → E k → False)

include sep in
theorem joint (F : A × B → ℝ) :
    (𝔼 h, F (x.get h,(y (x.get h)).get h)) = 𝔼 ab, F ab := by
  let pay (p : (K → V) × (K → V)) := F (x.get p.1,(y (x.get p.1)).get p.1)
  have e : (𝔼 p, pay p) = 𝔼 h, F (x.get h,(y (x.get h)).get h) := by
    rw [ex_prod]
    simp only [pay,Fintype.expect_const]
  rw [← e,← ex_equiv (exchange D) pay,ex_prod,ex_prod]
  refine Eq.trans ?_ (x.law (fun a => 𝔼 b, F (a,b)))
  refine expect_congr rfl fun h _ => ?_
  refine Eq.trans ?_ ((y (x.get h)).law (fun b => F (x.get h,b)))
  refine expect_congr rfl fun g _ => ?_
  have hx : x.get ((exchange D (h,g)).1) = x.get h :=
    x.localRead _ _ fun k hk => if_pos hk
  have hy : (y (x.get h)).get ((exchange D (h,g)).1) = (y (x.get h)).get g :=
    (y (x.get h)).localRead _ _ fun k hk => if_neg (fun hd => sep k hd hk)
  unfold pay
  rw [hx,hy]

def bind (sep : ∀ k, D k → E k → False) : Reader K V (A × B) (fun k => D k ∨ E k) where
  get h := (x.get h,(y (x.get h)).get h)
  localRead := by
    intro h g eq
    rw [x.localRead h g (fun k hk => eq k (.inl hk))]
    exact congrArg (Prod.mk _) ((y (x.get g)).localRead h g (fun k hk => eq k (.inr hk)))
  law := joint x y sep

#print axioms joint
end Reader
end
end Uniform2754.Calls
