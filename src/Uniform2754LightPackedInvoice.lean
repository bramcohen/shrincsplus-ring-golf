import Uniform2754LightBankLoad
import Uniform2754LightProductBank

/-! UNTESTED. A reference invoice for the saved loads. The cold,
hot and quiet rows and the weights are read directly. The fees
come from packed words, and arrival digits determine the source
limits. The numerical ceiling still needs evaluation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open Reentry.Partial Reentry.Partial.Flex WideFinal
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def packed (t : Fin 28) (depth : ℕ) (base : Fin 3 → ℕ → Menu) : BankLoad :=
  let q := t.val+1
  { cuts := settingsAt t
    bases := fun i m g j => max 1 (base i m g j)
    depth := depth
    cut := id
    cold := fun z => coldRows q 0 z 0 0
    hot := fun z => hotRows q 0 z 0 0
    quiet := fun z => quietRows q 0 z 0 0
    weight := fun h i d k e l s m =>
      let mask := LightMaskList.maskOf m
      WideFinal.weight 5 (Event.width i) k (fun b => if b then l else e)
        q (q-(k+e+l)) (e+l) s (Partial.due h d mask) mask
    bank := fun h => FeeArrays.TicketWord.productBank q h
      (FeeArrays.TicketWord.fastFront q) (FeeArrays.TicketWord.fastBack q) }

theorem packed_valid (t : Fin 28) (depth : ℕ) (base : Fin 3 → ℕ → Menu) :
    (packed t depth base).Valid (t.val+1) := by
  refine ⟨fun _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · exact fun h => FeeArrays.TicketWord.productFast (t.val+1) h (by omega)
  · intro z _ a j _ _
    exact le_rfl
  · intro z _ _ a j _ _
    exact ⟨le_rfl, le_rfl⟩
  · intro h i d k e l _ s _ m _
    dsimp only
    intro _ _ _ _
    exact le_rfl

theorem packed_joined (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 18)
    (depth : ℕ) (base : Fin 3 → ℕ → Menu) :
    joined t ≤ ((((packed t depth base).load t).inputs t).ceiling t : ℚ) / 10^9 := by
  have ok := (packed_valid t depth base).unpacked (t := t)
    (fun i m _ g j _ => Nat.zero_lt_one.trans_le (le_max_left 1 (base i m g j)))
    (fun _ => rfl) (fun bad => False.elim ((Nat.not_lt_of_ge hi) bad))
  exact ok.joined_le lo

#print axioms packed_joined
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
