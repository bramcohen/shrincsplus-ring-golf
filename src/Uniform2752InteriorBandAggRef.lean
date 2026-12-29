import Uniform2752InteriorBandGapRef

/-! Each physical profile contributes to exactly one triple in
the reference box. The aggregate includes all those triples. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile
open Uniform2752InteriorBandSieveRef (minimal)
open Uniform2752InteriorBandSieveBinsRef
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem list_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

def tags (v : Key) := (v.a,v.z,v.e)

def cells := range 7 ×ˢ range 7 ×ˢ range 3

theorem box_eq (f : ℕ → ℕ → ℕ → ℕ) :
    boxSum f = ∑ t ∈ cells, f t.1 t.2.1 t.2.2 := by
  simp only [boxSum,list_range,cells,sum_product]

def group (m b g c : ℕ) (v : Key) :=
  v.m = m ∧ v.g = g ∧ eta v.a v.z = b ∧ 7*v.e + v.z = c

theorem aggregate (m b g c : ℕ) (A : Finset Key)
    (mem : ∀ v ∈ A, Box v ∧ group m b g c v) :
    ∑ v ∈ A, minimal v.m v.g v.a v.z v.e * fee v.a v.z ≤ agg m b g c := by
  have into : A.image tags ⊆ cells := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨_,a,z,e⟩ := (mem v hv).1
    exact mem_product.mpr ⟨mem_range.mpr a,mem_product.mpr ⟨mem_range.mpr z,mem_range.mpr e⟩⟩
  have inj : Set.InjOn tags A := by
    rintro ⟨m₁,g₁,a,z,e⟩ h₁ ⟨m₂,g₂,a',z',e'⟩ h₂ eq
    obtain ⟨u,v,_⟩ := (mem _ h₁).2
    obtain ⟨r,s,_⟩ := (mem _ h₂).2
    simp only [tags,Prod.mk.injEq] at eq
    rw [Key.mk.injEq]
    exact ⟨u.trans r.symm,v.trans s.symm,eq.1,eq.2.1,eq.2.2⟩
  rw [agg,box_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg into (fun _ _ _ => Nat.zero_le _))
  rw [sum_image inj]
  refine le_of_eq (sum_congr rfl fun v hv => ?_)
  obtain ⟨a,z,h,k⟩ := (mem _ hv).2
  rw [a,z]
  exact (if_pos (show eta (tags v).1 (tags v).2.1 = b ∧ 7*(tags v).2.2 + (tags v).2.1 = c from ⟨h,k⟩)).symm

#print axioms aggregate
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
