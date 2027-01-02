import Uniform2752LargeFirstRankHistory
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
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

def directionCost (L : Law) (f : Option (Fin 4)) (i : FirstState) (m : Fin 15) : ℚ :=
  let u := m.val-must f
  ((L.price i.2 - i.1.val).descFactorial u : ℚ) /
    16^(i.1.val+m.val) / (4096^u * (u.factorial : ℚ))

theorem fixed_cancel (L : Law) (f : Option (Fin 4)) (i : FirstState) (m : Fin 15) :
    fixedCost L f i m * (L.words : ℚ) ^ (i.1.val+m.val+1) = directionCost L f i m := by
  have h : (L.words : ℚ) ≠ 0 := by exact_mod_cast L.positive.ne'
  unfold fixedCost directionCost
  dsimp only
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_pow,pow_succ]
  congr 1
  field_simp

end Rank
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def directionFee (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (c : Change)
    (z : Fin 11) (M : Miss) :=
  let s := (p.rates k).slots p.initial j z
  Rank.directionCost s.law (compulsory c z) (t.state z.castSucc) (t.arrivals z) *
    s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z) M

theorem cancel_volume (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (c : Change)
    (M : Fin 11 → Miss) :
    (∏ z, p.observedCost k j t c z (M z)) * (rankVolume t : ℚ) =
      ∏ z, p.directionFee k j t c z (M z) := by
  have words (z : Fin 11) : ((p.rates k).law z).words = Paths.radix z.val :=
    Rank.alphabet_size z
  rw [rankVolume,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun z _ => ?_
  rw [Nat.cast_pow,← words z,observedCost,directionFee]
  rw [mul_right_comm]
  exact congrArg (fun x => x * _) (Rank.fixed_cancel ((p.rates k).law z)
    (compulsory c z) (t.state z.castSucc) (t.arrivals z))

theorem direction_charge (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (n : ℕ)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    (∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k v) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x with p.compatible k t r v c labels x, p.shiftCost k q j t n (Event.path k r) c x := by
  refine le_trans ?_ (p.rank_charge k j t r v n c labels counts fits)
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun u _ => ?_)
  rw [mul_right_comm _ (p.shiftFactor k q t n),cancel_volume p k j t c]

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff

/-- Different tapes can contribute to the same history. The required budget is
pointwise on histories and only counts compatible tapes. -/
theorem pool_histories {I H : Type} [Fintype H] (D : Finset I) (fits : I → H → Prop)
    (weight bill : I → ℚ) (price : H → ℚ) (scale : ℚ)
    (scale0 : 0 ≤ scale) (price0 : ∀ x, 0 ≤ price x)
    (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (localBill : ∀ i ∈ D, bill i ≤ scale * ∑ x with fits i x, price x)
    (budget : ∀ x, (∑ i ∈ D with fits i x, weight i) ≤ 1) :
    (∑ i ∈ D, weight i * bill i) ≤ scale * ∑ x, price x := by
  calc
    _ ≤ ∑ i ∈ D, weight i * (scale * ∑ x with fits i x, price x) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (localBill i hi) (weight0 i hi)
    _ = scale * ∑ x, (∑ i ∈ D with fits i x, weight i) * price x := by
      simp only [sum_filter,mul_left_comm (weight _) scale,← mul_sum]
      congr 1
      simp only [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_right (budget x) (price0 x)).trans_eq (one_mul _)) scale0

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
