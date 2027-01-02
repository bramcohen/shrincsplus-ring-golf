import Uniform2752InteriorBandDonors

namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

variable {w : Finset ι → ℚ} {u : ι → ℚ} {fee : ℚ}

theorem compatible_sum (h : M.Hyp H P) (c : ρ → Conf ι) (w0 : ∀ m, 0 ≤ w m) :
    ∑ cv ∈ univ.filter (M.compat v I c) with heads (M.nonheads I c) cv = K,
      w cv.1 * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      ∑ m ∈ M.Mon v, w m * ∑ g ∈ injections m K, (∏ y ∈ K, M.edge (g y) y) := by
  let C := (univ.filter (M.compat v I c)).filter fun cv => heads (M.nonheads I c) cv = K
  have valid : ∀ cv ∈ C, cv.1 ∈ M.Mon v ∧ Fixed cv.1 K cv.2 := by
    intro cv hcv
    obtain ⟨hc,eq⟩ := mem_filter.mp hcv
    obtain ⟨⟨hm,tail,inj⟩,ok⟩ := (mem_filter.mp hc).2
    refine ⟨hm,(fun y => ?_),fun y x e => (tail y x e).1,inj⟩
    rw [← eq,heads,mem_filter]
    exact ⟨fun e => ⟨mem_filter.mpr (ok y e),e⟩,And.right⟩
  rw [← sum_fiberwise_of_maps_to (fun cv hc => (valid cv hc).1)]
  refine sum_le_sum fun m hm => ?_
  let F := C.filter fun cv => cv.1 = m
  have sub : F.image Prod.snd ⊆ injections m K := by
    intro g hg
    obtain ⟨cv,hcv,rfl⟩ := mem_image.mp hg
    obtain ⟨hc,e⟩ := mem_filter.mp hcv
    exact mem_filter.mpr ⟨mem_univ _,e ▸ (valid cv hc).2⟩
  have inj : Set.InjOn (fun p : Conf ι => p.2) (↑F : Set (Conf ι)) := by
    intro x ex y ey eq
    change x ∈ C.filter (fun cv => cv.1 = m) at ex
    change y ∈ C.filter (fun cv => cv.1 = m) at ey
    exact Prod.ext ((mem_filter.mp ex).2.trans (mem_filter.mp ey).2.symm) eq
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun g _ _ =>
    mul_nonneg (w0 m) (prod_nonneg fun y _ => edge_nonneg h _ _))
  rw [sum_image inj]
  exact le_of_eq (sum_congr rfl fun cv hc => by rw [(mem_filter.mp hc).2])
end

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

variable {w : Finset ι → ℚ} {u : ι → ℚ} {fee : ℚ}

def baseCost (M : Model ι ρ) (v : ρ) (r : ℚ) (m : Finset ι) :=
  M.κ v m * falling r M.B m.card

omit [Fintype ρ] in
theorem baseCost_nonneg (h : M.Hyp H P) (r : ℚ) (m : Finset ι) :
    0 ≤ M.baseCost v r m :=
  mul_nonneg (h.κ0 _ _) (div_nonneg (prod_nonneg fun _ _ => le_max_right _ _)
    (pow_nonneg h.B0.le _))

theorem first_payment (h : M.Hyp H P) (c : ρ → Conf ι) (r : ℚ)
    (a1 : ∀ x, 1 ≤ a x) (d0 : ∀ y, 0 ≤ d y)
    (cap : ∀ m ∈ M.Mon v, ∀ y ∈ K, ∑ x ∈ m ∩ D, M.reduced a y (some x) ≤ d y / M.B)
    (pay : ∀ W ⊆ K, ∑ m ∈ M.Mon v,
      M.baseCost v r m * (∏ x ∈ m, a x) * M.residual a (m \ D) W ≤
      fee * ∏ y ∈ W, u y / M.B) :
    ∑ cv ∈ univ.filter (M.compat v I c) with heads (M.nonheads I c) cv = K,
      M.κ v cv.1 * falling r M.B cv.1.card * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      fee * ∏ y ∈ K, (d y + u y) / M.B := by
  have e (y : ι) : (d y + u y) / M.B = u y / M.B + d y / M.B := by
    rw [add_comm,add_div]
  simp_rw [e]
  exact (compatible_sum h c (baseCost_nonneg (v := v) h r)).trans
    (donors h a1 (baseCost_nonneg h r) (fun y => div_nonneg (d0 y) h.B0.le) cap pay)

end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
