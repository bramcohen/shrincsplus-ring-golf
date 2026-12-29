import Uniform2752LargeFirstRouteHorizon

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Start
open InteriorFold.Bands.Boundary
variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]

theorem fiber_average (e : X ≃ A × B) (t : A) {q : ℕ} (S : Finset (Fin q))
    (f : (Fin q → X) → ℚ) :
    avg (fun a => if occupiedBy e t a = S then f a else 0) =
      fiber e t S f / ((Fintype.card A ^ q : ℕ) : ℚ) := by
  have right (x : Fin q → A) (y : Fin q → B) :
      occupiedBy e t ((peel e q).symm (x,y)) = centerSet t x := by
    simp [occupiedBy,peel]
  have card : Fintype.card (Fin q → A) = Fintype.card A ^ q := by
    rw [Fintype.card_fun,Fintype.card_fin]
  unfold fiber avg
  rw [← Equiv.sum_comp (peel e q).symm,Fintype.sum_prod_type,
    Fintype.card_congr (peel e q),Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div,
    sum_div,card,sum_filter]
  refine congrArg (fun z : ℚ => z / ((Fintype.card A ^ q : ℕ) : ℚ)) (sum_congr rfl fun x _ => ?_)
  by_cases h : centerSet t x = S <;> simp [right,h]

end Start
namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def tapeMask (p : Tapes (Fin q)) (w : Path) (v : Pool (Option (Fin q)) Ranks)
    (z : Fin 11) : Miss :=
  Rank.allMiss
    (fun l i => p.pos l (4*z.val+i.val) = w.site (4*z.val+i.val))
    (fun l i => p.dir l (4*z.val+i.val) = w.dir (4*z.val+i.val))
    (Rank.digitsAt z (v none z)) (fun l => Rank.digitsAt z (v (some l) z))

theorem mask_before (k : Fin 3) (a : Bucket q) (r : Ticket)
    (v : Pool (Option (Fin q)) Ranks) {p : Tapes (Fin q)}
    (pos : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i)
    (dir : ∀ l i, i < 44 → p.dir l i = (Event.path k (a l)).dir i) :
    tapeMask p (Event.path k r) v =
      projected k a r (select (label (participants k a r)) v) := by
  funext z
  rw [← projected_eq,Rank.ticket_mask]
  have cen (l : Fin q) :
      Rank.centered k z (rerank k r (v none)) (rerank k (a l) (v (some l))) =
        (fun i : Fin 4 => p.pos l (4*z.val+i.val) = (Event.path k r).site (4*z.val+i.val)) := by
    funext i
    unfold Rank.centered
    rw [site_rerank _ _ _ _ (by omega),site_rerank _ _ _ _ (by omega),pos l _ (by omega)]
  have fol (l : Fin q) :
      Rank.following k z (rerank k r (v none)) (rerank k (a l) (v (some l))) =
        (fun i : Fin 4 => p.dir l (4*z.val+i.val) = (Event.path k r).dir (4*z.val+i.val)) := by
    funext i
    unfold Rank.following
    rw [dir_rerank _ _ _ _ (by omega),dir_rerank _ _ _ _ (by omega),dir l _ (by omega)]
  ext i
  rw [tapeMask,Rank.mem_all,Rank.mem_all]
  simp only [Function.comp_apply,cen,fol,Rank.ticketDigits,rank_rerank]

end Refresh
namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem law_average {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (g : X → Y) (F : Y → ℚ) :
    (∑ y, avg (fun x => if g x = y then (1 : ℚ) else 0) * F y) =
      avg (fun x => F (g x)) := by
  unfold avg
  simp only [div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul]
  rw [← sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]

def maskRate (p : Tapes (Fin q)) (w : Path) (M : Fin 11 → Miss) : ℚ :=
  avg fun v => if tapeMask p w v = M then (1 : ℚ) else 0

theorem maskRate_nonneg (p : Tapes (Fin q)) (w : Path) (M : Fin 11 → Miss) :
    0 ≤ maskRate p w M := by
  unfold maskRate avg
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem mask_average (k : Fin 3) (a : Bucket q) (r : Ticket)
    {p : Tapes (Fin q)}
    (pos : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i)
    (dir : ∀ l i, i < 44 → p.dir l i = (Event.path k (a l)).dir i)
    (F : (Fin 11 → Miss) → ℚ) :
    (∑ M, maskRate p (Event.path k r) M * F M) =
      avg (fun w => F (projected k a r w)) := by
  letI : ∀ z, Nonempty (Ranks z) := fun z => ⟨⟨0,(Paths.limits z.val).1⟩⟩
  refine Eq.trans ?_ (avg_select (participants k a r) (fun w => F (projected k a r w)))
  unfold maskRate
  refine Eq.trans (law_average (tapeMask p (Event.path k r)) F) ?_
  exact congrArg avg (funext fun v => congrArg F (mask_before k a r v pos dir))

end Refresh
namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem rate_before (k : Fin 3) (a : Bucket q) (r : Ticket)
    {p : Tapes (Fin q)}
    (pos : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i)
    (dir : ∀ l i, i < 44 → p.dir l i = (Event.path k (a l)).dir i)
    (M : Fin 11 → Miss) :
    maskRate p (Event.path k r) M = maskRate (Event.tapes k a) (Event.path k r) M := by
  apply congrArg avg
  funext v
  rw [mask_before k a r v pos dir,
    mask_before k a r v (p := Event.tapes k a) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]

end Refresh
namespace Refresh
open Contacts Paths Batch
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem scheduled_labels (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (K : Consts) (T : ℕ → Terms) (r : Ticket) (a : Bucket q) :
    scheduledSum P k j b t K T r a ≤
      ∑ M, maskRate (Event.tapes k a) (Event.path k r) M * labeled P k j b t a r M K T := by
  rw [mask_average k a r (p := Event.tapes k a) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun M => labeled P k j b t a r M K T)]
  exact avg_order fun _ => expanded_le_labeled P k j b t a r _ K T

end Refresh
#print axioms Start.fiber_average
#print axioms Refresh.mask_before
#print axioms Refresh.mask_average
#print axioms Refresh.rate_before
#print axioms Refresh.scheduled_labels
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
