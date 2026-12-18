import Uniform2754OutsideTripleTensorCover
import Uniform2754OutsideTripleSparseTwo
import Uniform2754OutsideTripleSparseMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

def parent (k : Fin 3) (r : Ticket) (t : ℕ) (x : Ticket) :=
  Pair ((Event.path k x).site t) (Sibling (Event.path k r) t)

private theorem uniqueParent {x y z : Site} {b : Bool}
    (hx : z = step x b) (hy : z = step y b) : x=y := by
  have h := Geometry.childInjective (eqChild _ _ _ _ (hx.symm.trans hy))
  apply Fin.ext
  unfold Geometry.same at h
  omega

private theorem chooseParent {x y : Site} (h : Pair x y) : ∃ b, y = step x b := by
  rcases h with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

theorem parentRate (k : Fin 3) (r : Ticket) (t : ℕ) (ht : t=7 ∨ t=19) (z : Terminal) :
    localCost k (parent k r t) z ≤ (2/2048*(2050/2048):ℚ) * baseCost k z := by
  have c : marginal k t ≤ (1:ℚ)/2048 := by
    rcases ht with rfl|rfl <;> fin_cases k <;> decide +kernel
  rw [show (2/2048:ℚ)=(↑(2:ℕ):ℚ)*(1/2048) by norm_num]
  refine menuCover k (univ : Finset Bool) (fun _ => t)
    (fun b x => Sibling (Event.path k r) t = step x b)
    (d:=2) (m:=1/2048) (by norm_num) (by simp) (fun _ _ => by omega)
    (fun _ _ => c) (fun _ _ _ _ => uniqueParent) (parent k r t) ?_ z
  intro x h
  obtain ⟨b,hb⟩ := chooseParent h
  exact ⟨b,mem_univ _,hb⟩

theorem pairRate (k : Fin 3) (r : Ticket) (z : Terminal) :
    localCost k (fun x => parent k r 7 x ∧ parent k r 19 x) z ≤
      (4/2048^2*(2050/2048):ℚ) * baseCost k z := by
  let Q := fun (b : Bool × Bool) (x y : Site) =>
    Sibling (Event.path k r) 7 = step x b.1 ∧ Sibling (Event.path k r) 19 = step y b.2
  let f := fun (b : Bool × Bool) (x : Ticket) => if tag k x=z then
    Masks.ind (Q b ((Event.path k x).site 7) ((Event.path k x).site 19)) else 0
  have bound (b) : avg (f b) ≤
      (marginal k 7 * Partial.siteRate (19-7) * (2050/2048)) * baseCost k z :=
    twoBound k (by decide : 7 ≤ 19) (by decide) (Q b)
      (fun _ _ _ _ h g => ⟨uniqueParent h.1 g.1,uniqueParent h.2 g.2⟩) z
  have hn (x) (b) (_ : b ∈ univ) : 0 ≤ f b x :=
    by unfold f Masks.ind; split_ifs <;> norm_num
  calc
    _ ≤ avg (fun x => ∑ b, f b x) := by
      unfold localCost
      apply avgMono
      intro x
      by_cases h : tag k x=z
      · by_cases p : parent k r 7 x ∧ parent k r 19 x
        · obtain ⟨u,hu⟩ := chooseParent p.1
          obtain ⟨v,hv⟩ := chooseParent p.2
          have e : Q (u,v) ((Event.path k x).site 7) ((Event.path k x).site 19) := ⟨hu,hv⟩
          simpa only [f,h,if_true,Masks.ind,if_pos p,if_pos e] using
            single_le_sum (hn x) (mem_univ (u,v))
        rw [if_pos h,Masks.ind,if_neg p]
        exact sum_nonneg (hn x)
      rw [if_neg h];exact sum_nonneg (hn x)
    _ = ∑ b, avg (f b) := by unfold avg;rw [sum_comm,sum_div]
    _ ≤ ∑ _b : Bool × Bool, (marginal k 7 * Partial.siteRate (19-7) * (2050/2048)) *
        baseCost k z := sum_le_sum fun b _ => bound b
    _ = _ := by
      have hm : marginal k 7 = (1:ℚ)/2048 := by fin_cases k <;> decide +kernel
      have hg : Partial.siteRate (19-7) = (1:ℚ)/2048 := by decide +kernel
      rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,hm,hg]
      push_cast
      ring

#print axioms parentRate
#print axioms pairRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
