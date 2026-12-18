import Uniform2754ChainRepairPhysicalColors
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

def palette (E M B D : Finset I) (r j k a c : ℕ) :=
  (E.powersetCard r).biUnion fun R =>
    ((M∪R).powersetCard j).biUnion fun J =>
      ({R}: Finset (Finset I)) ×ˢ ({J}:Finset (Finset I)) ×ˢ
        ((M∪R)\J).powersetCard k ×ˢ B.powersetCard a ×ˢ D.powersetCard c

theorem paletteSize (E M B D : Finset I) (r j k a c : ℕ) :
    (palette E M B D r j k a c).card ≤
      E.card.choose r * ((M.card+r).choose j * ((M.card+r-j).choose k *
      (B.card.choose a * D.card.choose c))) := by
  unfold palette
  refine card_biUnion_le.trans ?_
  rw [←card_powersetCard r E,←smul_eq_mul,←sum_const]
  refine sum_le_sum ?_
  intro R hr
  have less : (M∪R).card≤M.card+r := by
    have := (mem_powersetCard.mp hr).2
    exact (card_union_le M R).trans (by omega)
  refine card_biUnion_le.trans ?_
  refine le_trans (b:=(M∪R).card.choose j * _) ?_ (Nat.mul_le_mul_right _ (Nat.choose_le_choose j less))
  rw [←card_powersetCard j (M∪R),←smul_eq_mul,←sum_const]
  refine sum_le_sum ?_
  intro J hJ
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hJ
  rw [card_product,card_product,card_product,card_product,card_singleton,card_singleton,
    one_mul,one_mul,card_powersetCard,card_powersetCard,card_powersetCard,card_sdiff_of_subset sub,eq]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose k (Nat.sub_le_sub_right less j))
#print axioms paletteSize
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

