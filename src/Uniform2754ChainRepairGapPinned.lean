import Uniform2754ChainRepairGapCollect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
    {k : Fin 3} {z : Core k} {T : Tail H} {Y : Bill H}
structure Ranked (k : Fin 3) (z : Core k) (b : ℕ) (T : Tail H) (Y : Bill H) : Prop where
  low : ∀ e a r,0 ≤ T e a r
  high : ∀ i g,0 ≤ Y i g
  transfer : ∀ r i, Carries (routeOf k) Prod.fst (routeOf k z) b
    (entered (routeOf k z) b T b r i) (Y i)

theorem pinned (hb : b ≤ 11) (o : Ranked k z b T Y) (d : Bool)
    (n : ℕ) (hn : n ≤ b) (i j : Bool) (r : Ranks H) :
    Carries (routeOf k) Prod.fst (routeOf k z) (b-n)
      (entered (routeOf k z) b T (b-n) r i)
      (unfoldTo (Event.width k) b (takeChanges (z.2,d)) Y n i j) := by
  have hu := widthOK k
  have hw : ((routeOf k z).site 0).val < Event.width k := z.1.isLt
  induction n generalizing i j r with
  | zero => rw [Nat.sub_zero];exact o.transfer _ _
  | succ n ih =>
    let c : Fin 11 := ⟨b-(n+1),by omega⟩
    have hc : c.val<11 := c.isLt
    have t : c.val+1=b-n := by unfold c;simp;omega
    intro S A M g old
    have e : stencil c.val (word (takeChanges (z.2,d)) c.val) = flipWord (routeOf k z) (4*c.val) := by
      rw [word,dif_pos hc];exact corrected k z d c
    refine le_trans (sum_le_sum fun x _ => enteredStep _ b hb o.low c (by omega) i r (routeOf k ∘ x)) ?_
    rw [unfoldTo,linear,advanceFee,sum_comm,mul_sum]
    unfold c at e; rw [e]
    apply sum_le_sum
    intro m _
    refine indexedStep hu hw hc m (needMask i m) mark4 safe4
      (fun z t => enteredPos _ _ o.low _ _ _) (unfoldPos _ b _ o.high n _ _) ?_ S A M g old
    intro f y
    rw [t]
    exact ih (by omega) (pending m) (paid j m) (put c (f,y) r)
#print axioms pinned
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
