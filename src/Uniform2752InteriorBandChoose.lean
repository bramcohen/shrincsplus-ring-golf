import Uniform2752InteriorBandSplitDonors

/-! Sum the possible sets of heads assigned to large donors.
The binomial factor counts sets of named heads, with no ordering
factor for destinations within either class. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

variable {T : Finset (Finset ι)} {w : Finset ι → ℚ} {u : ι → ℚ} {fee : ℚ}

def binSum (C : ℕ → ℕ → ℚ) (h : ℕ) :=
  ∑ i ∈ range (h+1), (h.choose i : ℚ) * C i (h-i)

theorem residual_bill (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x) (D : Finset ι)
    (part : Finset ι → Finset ι) (C : ℕ → ℕ → ℚ)
    (w0 : ∀ m ∈ T, 0 ≤ w m) (u0 : ∀ y, 0 ≤ u y)
    (row : ∀ W ⊆ K, ∑ m ∈ T, w m *
      (M.residual a (part m \ D) W * M.residual a (part m ∩ D) (K \ W)) ≤
        C W.card (K \ W).card * ∏ y ∈ K, u y)
    (cap : binSum C K.card ≤ fee) :
    ∑ m ∈ T, w m * M.residual a (part m) K ≤ fee * ∏ y ∈ K, u y := by
  refine le_trans (sum_le_sum fun m hm =>
    mul_le_mul_of_nonneg_left (residual_split h a1 D) (w0 m hm)) ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun W hW => row W (mem_powerset.mp hW)) ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun y _ => u0 y)
  let g := fun i => C i (K.card-i)
  have eq : (∑ W ∈ K.powerset, C W.card (K \ W).card) =
      ∑ W ∈ K.powerset, g W.card := by
    exact sum_congr rfl fun W hW => by rw [card_sdiff_of_subset (mem_powerset.mp hW)]
  rw [eq,sum_powerset_apply_card]
  simp only [nsmul_eq_mul,g]
  exact cap

#print axioms residual_bill
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
