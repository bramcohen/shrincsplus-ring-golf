import Uniform2752InteriorBandDonors

/-! Restrict to compatible edges and use the falling price. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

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

#print axioms compatible_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
