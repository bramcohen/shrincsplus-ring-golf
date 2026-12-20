import Uniform2754CarrierSlotSortedPoly
import Uniform2754CarrierSlotPackets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def ticksAt (i k : ℕ) : Ticks :=
  if k=0 then ⟨1,if i+1=36 then 2 else 1⟩
  else ⟨1+2^k,3*2^(k-1+(if i+1≤34 then 0 else if i+1=35 then 1 else 2))⟩

theorem tariff_ticks : ∀ i : Fin 36, ∀ k : Fin 8,
    Wide.Repair.tariff i.val k.val 1 false = ((ticksAt i.val k.val).plain : ℚ) ∧
    Wide.Repair.tariff i.val k.val 1 true * 512 = ((ticksAt i.val k.val).used : ℚ) := by
  decide +kernel

theorem rule_ticks {s : ℕ} (last : s+4 ≤ 36) (q : ℕ) (d : Fin 4) (p : Policy) :
    Matches (ruleOf q s d p) (ticksAt (s+d.val)) := by
  intro k hk
  change k < cut s d at hk
  have lt : k < 8 := by unfold cut at hk; split at hk <;> omega
  have eq := tariff_ticks ⟨s+d.val,by omega⟩ ⟨k,lt⟩
  simp only [ruleOf,rateOf,stampVisit,dif_pos last,min_eq_left (by omega : k ≤ 7),
    Visit.fee,Visit.date]
  exact eq

theorem rule_bounded (s q : ℕ) (d : Fin 4) (p : Policy)
    (small : ∀ j r g l, stop p j r g = some l → l ≤ 3) :
    Bounded (ruleOf q s d p) where
  valid := fun k => ⟨markerNN (stampVisit s d k) true,markerNN (stampVisit s d k) false⟩
  cut_pos := by change 0 < cut s d; unfold cut; split <;> decide
  stop := small
  go := by
    intro j r g h e
    have pos : 0 < g := by
      change stop p j r g = none at e
      by_contra ne
      simp [stop,Nat.eq_zero_of_not_pos ne] at e
    exact ((ready_eq q s d p j g).mp h pos).1

#print axioms rule_ticks
#print axioms rule_bounded
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
