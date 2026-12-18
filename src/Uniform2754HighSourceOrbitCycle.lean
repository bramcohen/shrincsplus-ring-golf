import Uniform2754HighSourceOrbitArea
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def succSite (u : Site) : Site := ⟨(u.val+1)%2049,Nat.mod_lt _ (by decide)⟩
theorem cycleInj : Function.Injective succSite := by
  intro u v e
  have h := congrArg Fin.val e
  change (u.val+1)%2049=(v.val+1)%2049 at h
  exact Fin.ext (by omega)
def residue (y : Site) (j : ℕ) (u : Site) :=
  (((y.val:ℤ)-((u.val * 2^j : ℕ):ℤ))%2049).toNat
theorem residueBound (y : Site) (j : ℕ) (u : Site) : residue y j u ≤ 2048 := by
  unfold residue
  omega

theorem residueStep (y : Site) (j : ℕ) (u : Site) :
    (residue y j (succSite u)+2^j)%2049=residue y j u := by
  have e : ((succSite u).val * 2^j)%2049 = (u.val * 2^j + 2^j)%2049 := by
    unfold succSite
    dsimp only
    rw [Nat.mod_mul_mod,Nat.add_mul,one_mul]
  have h := congrArg Int.ofNat e
  simp only [Int.ofNat_eq_coe,Int.natCast_emod] at h
  rw [Int.natCast_add] at h
  unfold residue
  omega

theorem wrap {A : Finset Site} {j : ℕ} {y u : Site} (l : j ≤ 11)
    (hit : u ∈ (hits A j y).image Prod.fst) :
    2049+residue y j u ≤ residue y j (succSite u)+2^j := by
  obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp hit
  obtain ⟨g,r⟩ := mem_filter.mp hx
  have v := congrArg Fin.val r
  change (x.val * 2^j+b)%2049=y.val at v
  have bnd : b < 2^j := mem_range.mp (mem_product.mp g).2
  have m : 2^j ≤ 2048 := Nat.pow_le_pow_right (by decide : 0<2) l
  have key := congrArg Int.ofNat v
  simp only [Int.ofNat_eq_coe,Int.natCast_emod,Int.natCast_add] at key
  have eq : residue y j x=b := by unfold residue;omega
  have w := residueStep y j x
  dsimp only
  omega
#print axioms wrap
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
