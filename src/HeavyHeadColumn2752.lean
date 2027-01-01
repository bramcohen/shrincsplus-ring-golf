import HeavyHeadInterior2752

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
namespace View
variable (f : View) (b : Site) (i : Fin 9) (N : ℕ)

theorem supported :
    Supports i.val (f.offset b) (f.residue b) (fun j : Fin N => f.cell b i j.val) (1/2048) := by
  intro j nz
  have test : f.Test b i j.val := by
    by_contra no
    exact nz (if_neg no)
  obtain ⟨_,eq,lt,⟨l,h⟩,reach⟩ := (show f.Test b i j.val from test)
  refine ⟨l,h,f.skip b i,eq,lt,reach,?_⟩
  rw [cell,if_pos test,mul_one_div]

theorem guard_col (g : guard b = true) (w : f.Window b) (ok : f.Allowed b) (lo : 3 ≤ i.val) :
    ∑ j : Fin N, f.cell b i j.val ≤ (2^(i.val+1)-1) * f.allowance b := by
  have win : 9 ≤ f.offset b ∧ f.offset b ≤ 19 := by simpa [Window,g] using w
  have dest : Guard.Destination (f.offset b) (f.residue b) := ⟨win.1,ok.2 g⟩
  let T := univ.filter fun j : Fin N => f.Test b i j.val
  have eq : (∑ j : Fin N, f.cell b i j.val) =
      (∑ _j ∈ T, ((2:ℚ)^(10-f.skip b i)-1)) / 2048 := by
    rw [sum_div]
    unfold T
    rw [sum_filter]
    rfl
  rw [eq]
  by_cases h : T.Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨_,date,lag,_⟩ := (mem_filter.mp hj).2
    have bound := Guard.interior T date lo (by omega) lag dest (fun k hk => by
      obtain ⟨_,_,_,inside,r⟩ := (mem_filter.mp hk).2
      exact ⟨inside.1,inside.2,r⟩)
    rw [allowance,interiorPart,g,if_pos rfl,if_pos win,← mul_div_assoc]
    exact div_le_div_of_nonneg_right bound (by norm_num)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty,zero_div]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (f.allowance_nn b)

theorem column_cap (ok : f.Allowed b) (lo : 3 ≤ i.val) :
    ∑ j : Fin N, f.cell b i j.val ≤ (2^(i.val+1)-1) * f.allowance b := by
  by_cases w : f.Window b
  · cases g : guard b
    · have win : 10 ≤ f.offset b ∧ f.offset b ≤ 19 := by simpa [Window,g] using w
      have dst : f.offset b = 10 → 1536 ≤ f.residue b ∧ f.residue b ≤ 2048 :=
        fun e => ⟨ok.1 g e,by unfold residue coord; omega⟩
      have a : f.allowance b = rho (f.offset b) * (1/2048) := by
        simp only [allowance,interiorPart,g,Bool.false_eq_true,if_false,if_pos win]
        ring
      rw [a]
      exact Columns.column (by omega) win.1 dst (by norm_num) (f.supported b i N)
    exact f.guard_col b i N g w ok lo
  have zero (j : Fin N) : f.cell b i j.val = 0 := by unfold cell; exact if_neg (fun t => w t.1)
  simp_rw [zero,sum_const_zero]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (f.allowance_nn b)
end View

end Late
#print axioms Late.View.supported
#print axioms Late.View.guard_col
#print axioms Late.View.column_cap
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
