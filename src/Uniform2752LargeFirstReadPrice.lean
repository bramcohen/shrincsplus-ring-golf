import Uniform2752LargeFirstReadCopies

/-! Cancel the factorial and direction denominators against the
number of available moves without dividing by a price. The unused
compulsory fill is a free word when the block has no forced run. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace Rank

def spare (f : Option (Fin 4)) (m : ℕ) := m - must f + 1 - m

theorem spare_eq (f : Option (Fin 4)) (m : ℕ) :
    m - must f + 1 = m + spare f m := by
  have h : must f ≤ 1 := by unfold must; split <;> decide
  unfold spare
  omega

theorem fill_card (c m : ℕ) : Fintype.card (Fill c m) = 16^(c + m + 1) := by
  simp only [Fill,Fintype.card_prod,Retained.Bits,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  rw [pow_succ 16,pow_add 16,mul_assoc]
  rfl

def orderedPrice (L : Law) (f : Option (Fin 4)) (i : FirstState) (m : Fin 15) : ℚ :=
  let u := m.val - must f
  ((L.price i.2 - i.1.val).descFactorial u : ℚ) / 4096^u

theorem price_cancel (L : Law) (f : Option (Fin 4)) (i : FirstState) (m : Fin 15) :
    (Fintype.card (Fill i.1.val (m.val - must f)) : ℚ) *
      ((m.val - must f).factorial : ℚ) * directionCost L f i m =
    16^(spare f m.val) * orderedPrice L f i m := by
  rw [fill_card,Nat.cast_pow,Nat.cast_ofNat,Nat.add_assoc,spare_eq,← Nat.add_assoc,pow_add]
  have h : (0 : ℚ) < ((m.val - must f).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos _
  unfold directionCost orderedPrice
  dsimp only
  field_simp

end Rank
namespace Tariff
open Contacts Cases Paths

def readPrice (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (c : Change)
    (z : Fin 11) (M : Miss) : ℚ :=
  let s := (p.rates k).slots p.initial j z
  let f := compulsory c z
  16^(Rank.spare f (t.arrivals z).val) *
    Rank.orderedPrice s.law f (t.state z.castSucc) (t.arrivals z) *
    s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z) M

theorem pad_volume (t : Timeline) (c : Change) :
    Fintype.card (Pads t c) = ∏ z, 16^((t.arrivals z).val - must (compulsory c z) + 1) := by
  unfold Pads
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro z _
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [pow_succ]
  rfl

theorem moves_price (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (c : Change)
    (M : Fin 11 → Miss) :
    (Fintype.card (Moves t c) : ℚ) * (∏ z, p.directionFee k j t c z (M z)) =
    (Fintype.card (Pads t c) : ℚ) * ∏ z, p.readPrice k j t c z (M z) := by
  rw [Fintype.card_prod,shuffle_card,← mul_assoc,mul_comm _ (Fintype.card (Pads t c)),
    Nat.cast_mul,mul_assoc]
  apply congrArg
  unfold Fills
  rw [Fintype.card_pi,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro z _
  unfold directionFee readPrice
  dsimp only
  rw [← mul_assoc,Rank.price_cancel]

#print axioms moves_price
#print axioms pad_volume
end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
