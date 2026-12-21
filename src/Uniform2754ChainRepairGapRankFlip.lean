import Uniform2754ChainRepairGapRankOverlap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

def reflect (a : Shape) : Shape := { a with y := 2048-a.y-a.g }
def mirror (u : Spot) : Spot := (u.1,size u.1-u.2)

theorem flip_follow (y x g z : ℤ) (j i : ℕ) (hj : j ≤ 11)
    (h : canFollow y x j (i,z)) :
    canFollow (2048-y-g) (size j-x) j (i,g*size i-z) := by
  let d := 11+i-j
  obtain ⟨t,l,r,e⟩ := h
  change t < size d at r
  change Geometry.same (size d*(1024+x)+t) (size i*y+(1024+z)) at e
  refine ⟨size d-1-t,by omega,?_,?_⟩
  · change size d-1-t < size d
    omega
  change Geometry.same (size d*(1024+(size j-x))+(size d-1-t))
    (size i*(2048-y-g)+(1024+(g*size i-z)))
  have mul : size d*size j = 2048*size i := by
    rw [← size_add,show d+j=11+i by unfold d; omega,size_add]
    rfl
  have eq : size d*(1024+(size j-x))+(size d-1-t) =
      2049*size d+2048*size i-1-(size d*(1024+x)+t) := by
    linear_combination mul
  rw [eq,show size i*(2048-y-g)+(1024+(g*size i-z)) =
    2048*size i+2048-(size i*y+(1024+z)) by ring]
  unfold Geometry.same at e ⊢
  omega

theorem layer_flip (a : Shape) (u : Spot) (i : ℕ) (hj : u.1 ≤ 11) :
    (layer a u i).card ≤ (layer (reflect a) (mirror u) i).card := by
  apply card_le_card_of_injOn (fun x => a.g * size i - x)
  · intro x h
    obtain ⟨r,e⟩ := mem_filter.mp h
    obtain ⟨l,s⟩ := mem_Icc.mp r
    exact mem_filter.mpr ⟨mem_Icc.mpr (show 0 ≤ a.g*size i-x ∧ a.g*size i-x ≤ a.g*size i by
      omega),flip_follow _ _ _ _ _ _ hj e⟩
  · intro x _ y _ e
    change a.g*size i-x = a.g*size i-y at e
    omega

#print axioms layer_flip
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
