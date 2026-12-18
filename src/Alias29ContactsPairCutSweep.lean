import Alias29ContactsPairCutRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
def unfoldTo (u b : ℕ) (x : Coin) (Y : Bill H) : ℕ → Local H
  | 0 => fun i _ => Y i
  | n+1 => linear u (b-(n+1)) (word x (b-(n+1))) defer (unfoldTo u b x Y n)

theorem priceToPos {F : Fee H} (w : Path) (b : ℕ) (f : ∀ i a, 0 ≤ F i a)
    (n : ℕ) (i : Bool) (a : H → Path) : 0 ≤ priceTo w b F n i a := by
  induction n generalizing i with
  | zero => exact f _ _
  | succ n ih =>
    rw [priceTo]
    apply sum_nonneg
    intro d _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro z _
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (ih _)
    exact le_rfl

theorem unfoldPos {Y : Bill H} (u b : ℕ) (x : Coin) (h : ∀ i g, 0 ≤ Y i g)
    (n : ℕ) : ∀ i j g, 0 ≤ unfoldTo u b x Y n i j g := by
  induction n with
  | zero => exact fun i _ => h i
  | succ n ih => exact fun i j g => positive _ _ _ _ i j g ih

variable {k : Fin 3} {z : Core k} {F : Fee H} {Y : Bill H}
structure Offer (k : Fin 3) (z : Core k) (b : ℕ) (F : Fee H) (Y : Bill H) : Prop where
  low : ∀ i a, 0 ≤ F i a
  high : ∀ i g, 0 ≤ Y i g
  transfer : ∀ i, Advances (routeOf k) Prod.fst (routeOf k z) b (F i) (Y i)

theorem sweepTo (hb : b≤11) (o : Offer k z b F Y) (d : Bool)
    (n : ℕ) (hn : n≤b) (i j : Bool) :
    Advances (routeOf k) Prod.fst (routeOf k z) (b-n)
      (priceTo (routeOf k z) b F n i)
      (unfoldTo (Event.width k) b (takeChanges (z.2,d)) Y n i j) := by
  have hu := widthOK k
  have hw : ((routeOf k z).site 0).val < Event.width k := z.1.isLt
  induction n generalizing i j with
  | zero =>
    rw [priceTo,Nat.sub_zero];exact o.transfer _
  | succ n ih =>
    let c := b-(n+1)
    have hc : c<11 := by unfold c;omega
    have t : c+1=b-n := by unfold c;omega
    intro S M g hp old
    have e : stencil c (word (takeChanges (z.2,d)) c) = flipWord (routeOf k z) (4*c) := by
      rw [word,dif_pos hc];exact corrected k z d ⟨c,hc⟩
    rw [priceTo,unfoldTo,linear,advanceFee,sum_comm,mul_sum]
    unfold c at e; rw [e]
    apply sum_le_sum
    intro m _
    have v := ih (by omega) (pending m) (paid j m)
    rw [←t] at v
    exact oneStep hu hw hc m (needMask i m) defer safeDefer (priceToPos _ b o.low n _)
      (unfoldPos _ b _ o.high n _ _) v S M g hp old

#print axioms sweepTo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
