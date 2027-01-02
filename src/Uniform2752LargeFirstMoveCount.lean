import Uniform2752LargeFirstCounted
import Uniform2752LargeFirstRankFibre
import Uniform2752LargeFirstMove

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

theorem double_count {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) :
    (univ.filter fun ab : A × B => P ab.1 ab.2).card =
      ∑ a, (univ.filter (P a)).card := by
  have one {X : Type} [Fintype X] (Q : X → Prop) :
      (univ.filter Q).card = ∑ x, if Q x then (1 : ℕ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  simp_rw [one]
  rw [Fintype.sum_prod_type]


theorem rankVolume_pos (t : Timeline) : 0 < (rankVolume t : ℚ) := by
  have h : 0 < rankVolume t :=
    prod_pos fun z _ => pow_pos (Paths.limits z.val).1 _
  exact_mod_cast h

def copies {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) : ℕ :=
  ∑ a : Fills t c, ∏ z,
    p.namedCount k t r v c labels (p.fill k t (Event.path k r) c a x) z

theorem move_bound {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧ (labels z).map (turn C) = compulsory c z)
    (x : p.History k t c) :
    (univ.filter fun u : Moves t c => p.compatible k t r v c labels
      (p.move k t (Event.path k r) c u x)).card ≤ p.copies k t r v c labels x := by
  let A := fun (a : Fills t c) (y : Shuffle t c) =>
    p.compatible k t r v c labels (p.move k t (Event.path k r) c (a,y) x)
  refine le_trans (double_count A).le ?_
  exact sum_le_sum fun a _ => p.named_bound k t r v c labels counts fits
    (p.fill k t (Event.path k r) c a x)

end Tariff
#print axioms Tariff.double_count
#print axioms Tariff.rankVolume_pos
#print axioms Tariff.move_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
