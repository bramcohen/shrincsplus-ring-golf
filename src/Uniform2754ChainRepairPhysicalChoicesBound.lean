import Uniform2754ChainRepairPhysicalPalette
import Uniform2754ChainRepairPhysicalRecover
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

theorem waitA (x : usable o a last p) :
    (waiting o p .a).card=(census p).a := by
  have none : used o p .a=∅ := by
    apply eq_empty_of_forall_notMem
    intro i m
    obtain ⟨ne,e⟩ := (mem_filter.mp m).2
    exact ne ((x.1 i).2 e)
  have e := splitCard o p .a
  rw [←usedCard,none,card_empty,add_zero,findCard] at e
  exact e

theorem waitC (o : I → Operation) (p : I → Lane) :
    (waiting o p .c).card=(census p).c-taken o p .c := by
  have e := splitCard o p .c
  rw [findCard] at e
  exact Nat.eq_sub_of_add_eq e

theorem choices (x : usable o a last p) :
    key o p ∈ palette (exits o) (markers o p) (idleSlots o a .b) (idleSlots o a .d)
      (taken o p .b + (taken o p .c+taken o p .d)-(markers o p).card)
      (taken o p .b) (taken o p .c) (census p).a ((census p).c-taken o p .c) := by
  refine mem_biUnion.mpr ⟨normal o p,mem_powersetCard.mpr ⟨departed x,?_⟩,?_⟩
  · rw [markerCard,normalCard]
  rw [unionLinks]
  have b : used o p .b⊆links o p :=
    fun i h => mem_union_left _ (mem_union_left _ h)
  have c : used o p .c⊆links o p \ used o p .b := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ hi),?_⟩
    intro h
    have r := (mem_filter.mp h).2.2
    have l := (mem_filter.mp hi).2.2
    rw [r] at l;contradiction
  refine mem_biUnion.mpr ⟨used o p .b,mem_powersetCard.mpr ⟨b,usedCard ..⟩,?_⟩
  exact mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr ⟨mem_singleton_self _,
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨c,usedCard ..⟩,mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨slotA x,waitA x⟩,mem_powersetCard.mpr ⟨slotC x,waitC ..⟩⟩⟩⟩⟩

#print axioms choices
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

