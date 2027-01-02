import Uniform2752LargeFirstNamedBlock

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

def namedCount {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (z : Fin 11) : ℕ :=
  let C := sameSite (bundle45 k v) (Event.path k r) z
  let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
  let a := compulsory c z
  let m := (t.arrivals z).val - must a
  let F := if a.isSome then Rank.forcedMatches a (x z).2.2.2 (Rank.forcedWord dirs (labels z)) else 16
  if hg : (C 0).card = (t.state z.castSucc).1.val then
    let g := (Ordering.listing _ hg).choose
    let E := ∀ j, ((x z).2.1 j).2 = dirs (g j)
    ∑ b : Fin m → Fin q with Function.Injective b ∧
      univ.image b = additional (freshSet C) (labels z),
      Rank.alignment (x z).2.2.1 (turn C) dirs b E F
  else 0

theorem named_bound {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧ (labels z).map (turn C) = compulsory c z)
    (x : p.History k t c) :
    p.matchCount k t r v c labels x ≤ ∏ z, p.namedCount k t r v c labels x z := by
  rw [match_product]
  refine Finset.prod_le_prod' fun z _ => ?_
  obtain ⟨hg,_,hm⟩ := counts z
  obtain ⟨hf,eq⟩ := fits z
  let C := sameSite (bundle45 k v) (Event.path k r) z
  have hb : (additional (freshSet C) (labels z)).card =
      (t.arrivals z).val - must (compulsory c z) := by
    rw [extra_count _ _ hf (turn C),eq,hm]
  simp only [namedCount,dif_pos hg.symm]
  exact p.block_named k t r v c labels x z hg.symm hb eq

theorem named_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D, weight i * ((∏ z, p.namedCount k t r (v i) c (labels i) x z : ℕ) : ℚ)) ≤
      (Fintype.card (Shuffle t c) : ℚ)) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  refine p.shuffle_pool k j t r n c D v labels weight weight0 counts fits ?_
  intro x
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (weight0 i hi)) (budget x)
  exact Nat.cast_le.mpr (p.named_bound k t r (v i) c (labels i) (counts i hi)
    (fun z => ⟨(fits i hi z).1,(fits i hi z).2.1⟩) x)

end Tariff
#print axioms Tariff.named_bound
#print axioms Tariff.named_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
