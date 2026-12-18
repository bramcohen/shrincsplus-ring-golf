import Alias29PartialWord
import Alias29ContactsPairRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
def missing (d : Fin 4) := univ.filter (fun m : Mask => d∈m)
def charge (b : Fin 11) (d : Fin 4) (w : Path) (incoming : Bool)
    (F : (H → Path) → ℚ) (a : H → Path) :=
  ∑ m ∈ missing d, avg (realWord w b.val (due incoming d m) m F a)
variable (b : Fin 11) (d : Fin 4) (w : Path) (incoming : Bool) (a : H → Path)
theorem avgOn {A : Type} [Fintype A] (S : Finset Mask) (f : A → Mask → ℚ) :
    avg (fun a => ∑ m ∈ S, f a m) = ∑ m ∈ S, avg (fun a => f a m) := by
  unfold avg;rw [sum_comm,sum_div]
theorem partialRank (F : (H → Path) → ℚ) (U V : Ranks H → ℚ)
    (nn : ∀ r, 0≤V r) (cap : avg V ≤ F a)
    (sub : ∀ z r, U (put b z r) ≤ if partialNeed b d incoming w a (put b z r) then V r else 0) :
    avg U ≤ charge b d w incoming F a := by
  let f (z : Row H b) (r : Ranks H) (m : Mask) :=
    if Duties w (4*b.val) (due incoming d m) a then
      Masks.ind (digitMask a w b.val m z.1 z.2) * V r else 0
  have lo (z r m) : 0 ≤ f z r m := by
    unfold f Masks.ind;split_ifs <;> simp [nn]
  have sel (z r) : U (put b z r) ≤ ∑ m ∈ missing d, f z r m := by
    refine (sub z r).trans ?_
    split
    · rename_i e
      obtain ⟨m,hm,h,g⟩ := choose b d incoming w a z r e
      refine le_trans ?_ (single_le_sum (f:=f z r) (fun j _ => lo z r j)
         (mem_filter.mpr ⟨mem_univ _,hm⟩))
      unfold f;rw [if_pos h,Masks.ind,if_pos g,one_mul]
    exact sum_nonneg (fun j _ => lo z r j)
  rw [Paired.expand b]
  refine le_trans (avgMono fun z => avgMono (sel z)) ?_
  simp_rw [avgOn]
  rw [charge]
  apply sum_le_sum
  intro m _
  rw [avgProd]
  apply avgMono
  intro z
  unfold f
  rw [realWord]
  split
  · simp_rw [avgTimes,avgRight]
    exact mul_le_mul_of_nonneg_left cap (nonnegAvg _)
  simp [avg]
#print axioms partialRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
