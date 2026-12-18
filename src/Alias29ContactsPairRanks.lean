import Alias29ContactsPairRequire
import Alias29ContactsPairSweep
import Alias29ContactsScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

variable {H : Type} [Fintype H] [DecidableEq H] (w : Path) (a : H → Path)
def realized (b : ℕ) (incoming seen : Bool) (r : Ranks H) :=
  if Need w a r b incoming seen then momentAt (w.site 44) (fun j => (a j).site 44) 1 else 0

theorem realizedPos (b : ℕ) (incoming seen : Bool) (r : Ranks H) :
    0 ≤ realized w a b incoming seen r := by
  unfold realized;split;exact momentPositive ..;exact le_rfl

theorem lastRealized (incoming seen : Bool) (r : Ranks H) :
    realized w a 11 incoming seen r ≤ finish w incoming seen a := by
  rw [realized]
  split
  · rename_i h
    have u : seen=true := h.2.2.resolve_right (by rintro ⟨t,l,b,_⟩;omega)
    rw [finish]
    split
    · rename_i q
      obtain ⟨_,k⟩ := h.1 q
      choose f g using k
      have inj : Function.Injective f := by
        intro x y e
        have v := g x
        rw [e,g y] at v
        cases x <;> cases y <;> cases d : w.dir (4*11-1) <;>
          simp [pairSite,d,Fin.ext_iff] at v ⊢ <;> omega
      let l : Bool ↪ H := ⟨f,inj⟩
      refine le_trans ?_ (single_le_sum (f:=fun e => lastEvent w a (lastRole e))
         (fun _ _ => lastPos ..) (mem_univ l))
      rw [lastEvent,if_pos]
      intro j
      unfold lastRole
      split
      · rename_i m;rw [m];exact g false
      split
      · rename_i m;rw [m];exact g true
      exact trivial
    simp [lastEvent,forcedEnd]
  exact finishPos ..

theorem avgRight {A : Type} [Fintype A] (f : A → ℚ) (c : ℚ) :
    avg (fun a => f a * c) = avg f * c := by
  unfold avg;rw [←sum_mul,div_mul_eq_mul_div]

theorem oneRealized (i : Fin 11) (incoming seen : Bool) (z : Row H i) (r : Ranks H) :
    realized w a i.val incoming seen (put i z r) ≤
      ∑ d : Mask, if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          realized w a (i.val+1) (pending d) (paid seen d) r else 0 := by
  let F (d : Mask) := if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          realized w a (i.val+1) (pending d) (paid seen d) r else 0
  have k (d) : 0≤F d := by
    unfold F Masks.ind;split_ifs <;> (try simp only [one_mul,zero_mul]) <;> first | exact realizedPos .. | exact le_rfl
  rw [realized]
  split
  · rename_i h
    obtain ⟨d,u,v,n⟩ := chooseMask w a i z r h
    refine le_trans ?_ (single_le_sum (f:=F) (fun j _ => k j) (mem_univ d))
    unfold F;rw [if_pos u,Masks.ind,if_pos v,one_mul,realized,if_pos n]
  exact sum_nonneg (fun d _ => k d)

theorem ranksBound (n : ℕ) (hn : n≤11) (incoming seen : Bool) :
    avg (realized w a (11-n) incoming seen) ≤ price w n incoming seen a := by
  induction n generalizing incoming seen with
  | zero =>
    have : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
    have : Nonempty (Strip H) := ⟨fun i _ => ⟨0,(Paths.limits i.val).1⟩⟩
    rw [price,Nat.sub_zero]
    simpa only [avgConst] using avgMono (lastRealized w a incoming seen)
  | succ n ih =>
    let i : Fin 11 := ⟨11-(n+1),by omega⟩
    have t : i.val+1=11-n := by unfold i;simp;omega
    rw [price,expand i]
    refine le_trans (avgMono (fun z => avgMono (oneRealized w a i incoming seen z))) ?_
    simp_rw [avgSeries]
    apply sum_le_sum
    intro d _
    rw [avgProd]
    apply avgMono
    intro z
    rw [realWord]
    split
    · rename_i e
      simp_rw [avgTimes,avgRight,t]
      exact mul_le_mul_of_nonneg_left (ih (by omega) _ _) (nonnegAvg _)
    · rename_i e
      simp only [avg,Finset.sum_const_zero,zero_div]
      exact le_rfl

#print axioms ranksBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
