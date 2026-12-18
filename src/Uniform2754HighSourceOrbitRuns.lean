import Uniform2754HighSourceOrbitCycle
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def exits (A : Finset Site) := A.image succSite \ A
def width (m q r i : ℕ) :=
    min (min m (2^i)) ((2^i*(m+q)+2048*r)/2049)

theorem outgoing (A : Finset Site) (j : ℕ) (y : Site) :
    (∑ u∈A,residue y j (succSite u)) ≤
    (∑ u∈A,residue y j u)+2048*(exits A).card := by
  rw [←sum_image cycleInj.injOn]
  have sub : A.image succSite ⊆ A ∪ exits A := by
    intro i hi
    by_cases m : i∈A
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,m⟩)
  refine le_trans (sum_le_sum_of_subset sub) ?_
  rw [sum_union (show Disjoint A (exits A) by exact disjoint_sdiff_self_right)]
  have h := sum_le_sum (s:=exits A) (fun i _ => residueBound y j i)
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact Nat.add_le_add_left h _

theorem hitsLe {K A : Finset Site} (sub : K ⊆ A) (j : ℕ) (hj : j ≤ 11) (y : Site) :
    2049*(hits K j y).card ≤ 2^j*A.card+2048*(exits A).card := by
  let U := (hits K j y).image Prod.fst
  have inc : U ⊆ A := by
    intro x hx
    obtain ⟨p,m,rfl⟩ := mem_image.mp hx
    exact sub (mem_product.mp (mem_filter.mp m).1).1
  have one (u : Site) : (if u∈U then 2049 else 0)+residue y j u ≤
      residue y j (succSite u)+2^j := by
    split
    · exact wrap hj (by assumption)
    rw [zero_add,←residueStep y j u]
    exact Nat.mod_le _ _
  have h := sum_le_sum (s:=A) fun i _ => one i
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,
    show A.filter (fun u => u∈U)=U by ext i; simp [and_iff_right_of_imp (show i∈U → i∈A from fun m => inc m)],
    show U.card=(hits K j y).card from card_image_of_injOn (leftInj K j y hj),
    smul_eq_mul,smul_eq_mul,mul_comm _ 2049,mul_comm _ (2^j)] at h
  have a := outgoing A j y
  omega

theorem paid {K A : Finset Site} (sub : K ⊆ A) {q : ℕ} (price : A.card ≤ K.card+q)
    (i : ℕ) (hi : i≤11) (y : Site) :
    (hits K i y).card ≤ width K.card q (exits A).card i := by
  refine le_min (hitBound K i y hi) ?_
  rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
  exact (hitsLe sub i hi y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ price) _)
#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
