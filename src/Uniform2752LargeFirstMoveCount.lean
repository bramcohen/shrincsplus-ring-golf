import Uniform2752LargeFirstNamedPool
import Uniform2752LargeFirstCounted
import Uniform2752LargeFirstMove
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def appliedCost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (c : Change) (M : Fin 11 → Miss) :=
  (∏ z, p.observedCost k j t c z (M z)) * p.shiftFactor k q t n

theorem applied_scale (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (c : Change) (M : Fin 11 → Miss) :
    p.appliedCost k q j t n c M * (rankVolume t : ℚ) =
      (∏ z, p.directionFee k j t c z (M z)) * p.shiftFactor k q t n := by
  rw [appliedCost,mul_right_comm,cancel_volume p k j t c]

theorem rank_fibre (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (n : ℕ)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (M : Fin 11 → Miss)
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    (∑ u : Pool (Option (Fin q)) Ranks with tapeMask (bundle45 k v) (Event.path k r) u = M,
        (1 : ℚ)) * (rankVolume t : ℚ) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x with p.historyMask k t (Event.path k r) c x = M ∧
          p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c M ∧
          p.compatible k t r v c labels x, (1 : ℚ) := by
  let b : Pool (Option (Fin q)) Ranks := fun _ z => ⟨0,(Paths.limits z.val).1⟩
  let F := fun (_ : Vector11) (N : Fin 11 → Miss) =>
    if N = M then (1 : ℚ) else 0
  rw [sum_filter]
  refine le_trans (tape_rank_sum k r v b t counts F).le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨E,inj,he⟩ := p.encode_history_mask k j t r v b c labels counts fits
  let S := Refresh.participants k (tapeBucket k r v b) r
  let N := fun w : Slice (Group S) Ranks =>
    tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w)
  letI : DecidableEq (p.History k t c) := Classical.typeDecidableEq _
  have sub : (univ.filter fun w => N w = M).image E ⊆
      univ.filter (fun x => p.historyMask k t (Event.path k r) c x = M ∧
        p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c M ∧
        p.compatible k t r v c labels x) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    have eq : p.historyMask k t (Event.path k r) c (E w) = N w :=
      funext fun z => (he w z).2.2.1
    have hM := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,eq.trans hM,?_,fun z => (he w z).1⟩
    change N w = M at hM
    rw [← hM,shiftCost,appliedCost]
    exact congrArg (fun y => y * p.shiftFactor k q t n)
      (prod_congr rfl fun z _ => (he w z).2.2.2)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le_one))
  rw [sum_image inj.injOn,sum_filter]

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
