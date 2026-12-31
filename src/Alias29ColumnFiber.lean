import Alias29ColumnOrbit
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (π : A → B)
def pre (b : B) : Finset A := univ.filter (fun a : A => π a = b)
def cost (f : A → ℚ) (b : B) := (∑ a ∈ pre π b, f a) / (pre π b).card
theorem positive (f : A → ℚ) (hf : ∀ a, 0 ≤ f a) (b : B) : 0 ≤ cost π f b :=
  div_nonneg (sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

theorem exactLaw (f : A → ℚ) :
    umean A f = ∑ b, ((pre π b).card:ℚ)/Fintype.card A * cost π f b := by
  rw [umean,←sum_fiberwise (s:=univ) (g:=π) (f:=f),sum_div]
  apply sum_congr rfl
  intro b _
  unfold cost
  by_cases h : (pre π b).card = 0
  · have e := card_eq_zero.mp h
    change (∑ a ∈ pre π b, f a)/_ = _
    simp [e]
  have nz : ((pre π b).card:ℚ) ≠ 0 := by exact_mod_cast h
  change (∑ a ∈ pre π b, f a)/_ = _
  rw [div_mul_eq_mul_div,←mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ nz]

theorem transfer (f : A → ℚ) (hf : ∀ a, 0 ≤ f a) (r : ℚ)
    (h : ∀ b : B, ((pre π b).card:ℚ)/Fintype.card A ≤ r / Fintype.card B) :
    umean A f ≤ r * umean B (cost π f) := by
  rw [exactLaw π f,umean,←mul_div_assoc,mul_sum,sum_div]
  apply sum_le_sum
  intro b _
  rw [←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (h _) (positive π f hf _)

variable {J : Type} [Fintype J]
def map (x : J → A) := fun i => π (x i)
theorem count (z : J → B) :
    (pre (map π) z).card = ∏ i, (pre π (z i)).card := by
  have e : pre (map π) z = Fintype.piFinset (fun i => pre π (z i)) := by
    ext x
    simp only [pre,map,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,funext_iff]
  rw [e,Fintype.card_piFinset]

theorem transferMany (f : (J → A) → ℚ) (hf : ∀ a, 0 ≤ f a) (r : ℚ)
    (h : ∀ b : B, ((pre π b).card:ℚ)/Fintype.card A ≤ r / Fintype.card B) :
    umean (J → A) f ≤ r^Fintype.card J * umean (J → B) (cost (map π) f) := by
  apply transfer _ _ hf
  intro z
  have t := prod_le_prod (s:=univ) (fun i _ => div_nonneg (Nat.cast_nonneg (α:=ℚ)
    (pre π (z i)).card) (Nat.cast_nonneg (Fintype.card A))) (fun i _ => h (z i))
  rw [count,Fintype.card_fun,Fintype.card_fun,Nat.cast_pow,Nat.cast_pow,Nat.cast_prod]
  simpa only [prod_div_distrib,prod_const,card_univ,div_pow] using t
#print axioms transferMany
end
end Short2755.Primary.RootGame.Alias29.Column

-- rss41004
