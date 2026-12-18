import Uniform2754ChainRepairGapSingle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {H : Type} [Fintype H] [DecidableEq H]
def clamp (c : ℕ) (r s : Ranks H) : Ranks H :=
  (fun i => if i.val<c then r.1 i else s.1 i,
   fun i => if i.val<c then r.2 i else s.2 i)

theorem clampZero (r s : Ranks H) : clamp 0 r s=s := by simp [clamp]

theorem clampPut (i : Fin 11) (z : Row H i) (r s : Ranks H) :
    clamp i.val r (put i z s) = clamp (i.val+1) (put i z r) s := by
  apply Prod.ext <;> funext j <;> by_cases e : j=i
  all_goals first
    | subst j; simp [clamp,put]
    | have d : j.val≠i.val := fun p => e (Fin.ext p)
      simp only [clamp,put,Function.update_of_ne e];split_ifs <;> first | rfl | omega

theorem clampFixed (i : Fin 11) (z : Row H i) (r s : Ranks H) :
    put i z (clamp i.val r (put i z s)) = clamp i.val r (put i z s) := by
  apply Prod.ext <;> funext j <;> by_cases e : j=i
  all_goals first | subst j;simp [clamp,put] | simp [put,Function.update_of_ne e]

variable {T : Tail H} (w : Path) (b : ℕ) (a : H → Path)
    (hb : b ≤ 11) (h : ∀ e a r,0 ≤ T e a r)
include h in
theorem positiveAt (e : Bool) (r : Ranks H) (c : ℕ) : 0 ≤ localFee w a b c T e r := by
  unfold localFee;split;exact h ..;exact le_rfl

include hb h in
theorem fixedWord (i : Fin 11) (hi : i.val<b) (incoming : Bool) (z : Row H i)
    (r : Ranks H) (fixed : put i z r=r) :
    localFee w a b i.val T incoming r  ≤ 
      ∑ d : Mask, if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          localFee w a b (i.val+1) T (pending d) r else 0 := by
  let G (d : Mask) := if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          localFee w a b (i.val+1) T (pending d) r else 0
  have k (d) : 0 ≤ G d := by
    unfold G Masks.ind;split_ifs <;> (try simp only [one_mul,zero_mul]) <;>
      first | exact positiveAt w b a h _ _ _ | exact le_rfl
  rw [localFee]
  split
  · rename_i h0
    obtain ⟨d,u,v,n,t⟩ := splitWord w a hb i hi z r incoming (by rwa [fixed])
    rw [fixed] at t
    refine le_trans ?_ (single_le_sum (f:=G) (fun j _ => k j) (mem_univ d))
    unfold G;rw [if_pos u,Masks.ind,if_pos v,one_mul,localFee,if_pos n,t,if_neg (ne_of_lt hi)]
  exact sum_nonneg (fun d _ => k d)
#print axioms fixedWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
