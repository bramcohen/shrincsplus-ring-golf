import Uniform2752LargeFirstReadPowers
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Tariff
variable (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket) (c : Change) (x : p.History k t c)

def idleWord (f : Option (Fin 4)) : ℕ := if f.isSome then 1 else 16

theorem idle_factor (f : Option (Fin 4)) (g : Fin (must f) → ℕ) :
    (if f.isSome then ∏ i, g i else 16) = (∏ i, g i) * idleWord f := by
  cases f
  · haveI : IsEmpty (Fin (must none)) := inferInstanceAs (IsEmpty (Fin 0))
    simp [idleWord]
  simp [idleWord]

theorem block_volume (z : Fin 11) :
    p.blockPower k t r c x z =
    (∏ i : Fin (t.state z.castSucc).1.val, p.volume k t r c x (.inl ⟨z,i⟩)) *
    ((∏ i : Fin ((t.arrivals z).val - must (compulsory c z)),
        p.volume k t r c x (.inr (.inl ⟨z,i⟩))) *
      ((∏ i : Fin (must (compulsory c z)), p.volume k t r c x (.inr (.inr ⟨z,i⟩))) *
        idleWord (compulsory c z))) := by
  simp only [blockPower,Rank.bitsFactor,entry_volume,extra_volume,fixed_volume,idle_factor]

theorem power_volume :
    p.totalPower k t r c x =
      (∏ a, (p.volume k t r c x a : ℚ)) * ∏ z, (idleWord (compulsory c z) : ℚ) := by
  unfold totalPower
  simp only [block_volume,Nat.cast_mul,Nat.cast_prod,prod_mul_distrib,Runs,Entries,Extras,Fixed,
    Fintype.prod_sum_type,Fintype.prod_sigma,mul_assoc]

#print axioms power_volume
end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
