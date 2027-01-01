import Uniform2752LargeFirstRankCharge

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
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
#print axioms Rank.fixed_cancel
#print axioms Tariff.cancel_volume
#print axioms Tariff.direction_charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
