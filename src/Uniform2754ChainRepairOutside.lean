import Uniform2754ChainRepairInvolution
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


namespace Coins
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

def narrow (T : Finset I) (x : I → X) (c : I → Y) := fun i : ↥T => (x i.val,c i.val)

theorem restricted {T : Finset I} {S : I → Finset X} {D : Finset ((I → X) × (I → Y))}
    {W : Finset (↥T → X × Y)} (m : ∀ z∈D,z.1∈Fintype.piFinset S ∧ narrow T z.1 z.2∈W) :
    D.card ≤ W.card * (∏ i : ↥(Tᶜ),(S i.val).card) * Fintype.card Y ^ (Fintype.card ↥(Tᶜ)) := by
  let outside := Fintype.piFinset fun i : ↥(Tᶜ) => S i.val
  let f := fun z : (I → X) × (I → Y) =>
    ((narrow T z.1 z.2,fun i : ↥(Tᶜ) => z.1 i.val),fun i : ↥(Tᶜ) => z.2 i.val)
  have h : Set.InjOn f (D : Set ((I → X) × (I → Y))) := by
    intro a _ b _ e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    obtain ⟨r,s⟩ := Prod.mk.inj p
    apply Prod.ext
    · funext i
      by_cases l : i∈T
      · exact congrArg Prod.fst (congrFun r ⟨i,l⟩)
      exact congrFun s ⟨i,mem_compl.mpr l⟩
    funext i
    by_cases l : i∈T
    · exact congrArg Prod.snd (congrFun r ⟨i,l⟩)
    exact congrFun q ⟨i,mem_compl.mpr l⟩
  have sub : D.card ≤ ((W ×ˢ outside) ×ˢ (univ:Finset (↥(Tᶜ) → Y))).card := by
    refine card_le_card_of_injOn f ?_ h
    intro z a
    exact mem_product.mpr ⟨mem_product.mpr ⟨(m z a).2,Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp (m z a).1 i.val⟩,mem_univ _⟩
  simpa only [outside,card_product,Fintype.card_piFinset,card_univ,Fintype.card_fun] using sub
#print axioms restricted
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

