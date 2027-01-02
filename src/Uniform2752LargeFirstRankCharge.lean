import Uniform2752LargeFirstRankHistory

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
variable {q : ℕ}

def compatible (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) : Prop :=
  ∀ z, tracks k r v z (labels z) (L := (p.rates k).law z)
    (a := compulsory c z) (i := t.state z.castSucc) (m := t.arrivals z) (x z)

theorem rank_charge (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (n : ℕ)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    (∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.observedCost k j t c z (tapeMask (bundle45 k v) (Event.path k r) u z)) *
          p.shiftFactor k q t n) * (rankVolume t : ℚ) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x with p.compatible k t r v c labels x, p.shiftCost k q j t n (Event.path k r) c x := by
  let b : Pool (Option (Fin q)) Ranks := fun _ z => ⟨0,(Paths.limits z.val).1⟩
  let F := fun (_ : Vector11) (M : Fin 11 → Miss) =>
    (∏ z, p.observedCost k j t c z (M z)) * p.shiftFactor k q t n
  refine le_trans (tape_rank_sum k r v b t counts F).le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨E,inj,he⟩ := p.encode_history k j t r v b c labels counts fits
  letI : DecidableEq (p.History k t c) := Classical.typeDecidableEq _
  have sub : univ.image E ⊆ univ.filter (p.compatible k t r v c labels) := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,fun z => (he w z).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => p.shiftCost_nonneg k q j t n (Event.path k r) c x))
  rw [sum_image inj.injOn]
  refine le_of_eq (sum_congr rfl fun w _ => ?_)
  unfold shiftCost F
  exact congrArg (fun y => y * p.shiftFactor k q t n)
    (prod_congr rfl fun z _ => (he w z).2.2.symm)

end Tariff
#print axioms Tariff.rank_charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
