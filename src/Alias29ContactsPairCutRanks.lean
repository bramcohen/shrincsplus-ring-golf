import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H] (w : Path) (b : ℕ)
def priceTo (F : Fee H) : ℕ → Fee H
  | 0 => F
  | n+1 => fun i a =>
      ∑ d : Mask, avg (realWord w (b-(n+1)) (needMask i d) d (priceTo F n (pending d)) a)
variable (a : H → Path) {T : Tail H} {F : Fee H} (hb : b≤11)
    (h : Residual b T F)
include h in
theorem feePos (i : Bool) (r : Ranks H) (c : ℕ) : 0≤localFee w a b c T i r := by
  unfold localFee;split;exact h.positive ..;exact le_rfl

include hb h in
theorem wordBound (i : Fin 11) (hi : i.val<b) (incoming : Bool) (z : Row H i) (r : Ranks H) :
    localFee w a b i.val T incoming (put i z r) ≤
      ∑ d : Mask, if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          localFee w a b (i.val+1) T (pending d) r else 0 := by
  let G (d : Mask) := if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          localFee w a b (i.val+1) T (pending d) r else 0
  have k (d) : 0≤G d := by
    unfold G Masks.ind;split_ifs <;> (try simp only [one_mul,zero_mul]) <;>
      first | exact feePos w b a h _ _ _ | exact le_rfl
  rw [localFee]
  split
  · rename_i h0
    obtain ⟨d,u,v,n,t⟩ := splitWord w a hb i hi z r incoming h0
    refine le_trans ?_ (single_le_sum (f:=G) (fun j _ => k j) (mem_univ d))
    unfold G;rw [if_pos u,Masks.ind,if_pos v,one_mul,localFee,if_pos n,t,if_neg (ne_of_lt hi),
      h.unchanged i hi]
  exact sum_nonneg (fun d _ => k d)

include h hb in
theorem ranks (n : ℕ) (hn : n≤b) (incoming : Bool) :
    avg (localFee w a b (b-n) T incoming) ≤ priceTo w b F n incoming a := by
  induction n generalizing incoming with
  | zero =>
    rw [priceTo,Nat.sub_zero]
    refine le_trans (avgMono ?_) (h.bound _ _)
    intro r
    rw [localFee,if_pos (rfl:b=b)]
    split
    · exact le_rfl
    exact h.positive ..
  | succ n ih =>
    let i : Fin 11 := ⟨b-(n+1),by omega⟩
    have t : i.val+1=b-n := by unfold i;simp;omega
    rw [priceTo,expand i]
    refine le_trans (avgMono (fun z => avgMono (wordBound w b a hb h i (by omega) incoming z))) ?_
    simp_rw [avgSeries]
    apply sum_le_sum
    intro d _
    rw [avgProd]
    apply avgMono
    intro z
    rw [realWord]
    split
    · simp_rw [avgTimes,avgRight,t]
      exact mul_le_mul_of_nonneg_left (ih (by omega) _) (nonnegAvg _)
    simp only [avg,Finset.sum_const_zero,zero_div];exact le_rfl

#print axioms ranks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
