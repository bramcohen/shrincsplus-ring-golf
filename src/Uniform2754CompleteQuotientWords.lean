import Uniform2754CompleteQuotientCodes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

namespace Coins.Account.CarrierEncode

variable {n s : ℕ} {k : Fin 3}

namespace OwnerCode
open Paired

abbrev Choices (n : ℕ) := ∀ i : Fin 11, Finset (Paired.Row (Fin n) i)

def words (n : ℕ) : DrawRanks n ≃
    (∀ i : Fin 11, Paired.Row (Fin n) i) × Leftovers n :=
  (readRanks n).trans (Equiv.prodCongr
    { toFun := rankRow
      invFun := fun v => (fun i => (v i).1,fun i => (v i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (Equiv.refl _))

def drawSet (D : Choices n) :=
  ((Fintype.piFinset D) ×ˢ univ).image (words n).symm

theorem drawCard (D : Choices n) :
    (drawSet D).card = (∏ i, (D i).card) * Fintype.card (Leftovers n) := by
  rw [drawSet,card_image_of_injective _ (words n).symm.injective,card_product,
    Fintype.card_piFinset,card_univ]

theorem memDraw {D : Choices n} {v : DrawRanks n} :
    v ∈ drawSet D ↔ ∀ i, rankRow (readRanks n v).1 i ∈ D i := by
  constructor
  · intro h
    obtain ⟨p,m,rfl⟩ := mem_image.mp h
    change ∀ i, (words n ((words n).symm p)).1 i ∈ D i
    rw [Equiv.apply_symm_apply]
    exact Fintype.mem_piFinset.mp (mem_product.mp m).1
  intro h
  refine mem_image.mpr ⟨words n v,mem_product.mpr ⟨?_,mem_univ _⟩,Equiv.symm_apply_apply ..⟩
  exact Fintype.mem_piFinset.mpr h

/-- The prefix code admits every completion after the aligned boundary. -/
def freeAfter (s : ℕ) (D : Choices n) := ∀ i : Fin 11, s/4 ≤ i.val → D i = univ

theorem frontMem {D : Choices n} {v : DrawRanks n}
    (free : freeAfter s D) (seen : ∀ i : Fin 11, i.val < s/4 →
      rankRow (readRanks n v).1 i ∈ D i) (u : DrawRanks n) :
    CarrierEncode.front s v u ∈ drawSet D := by
  apply memDraw.mpr
  intro i
  by_cases h : i.val < s/4
  · have e : rankRow (readRanks n (CarrierEncode.front s v u)).1 i =
        rankRow (readRanks n v).1 i := by
      refine Prod.ext (funext fun j => ?_) ?_
      · exact agreeRefresh _ (v.2 j) (u.2 j) i h
      exact agreeRefresh _ v.1 u.1 i h
    rw [e]
    exact seen i h
  rw [free i (le_of_not_gt h)]
  exact mem_univ _

theorem recordCard (k : Fin 3) (A : Finset Owner) (D : Choices n) :
    (codes k A (drawSet D)).card =
      A.card * copies k ^ n * ((∏ i, (D i).card) * Fintype.card (Leftovers n)) := by
  rw [codesCard,drawCard]

#print axioms frontMem
#print axioms recordCard

end OwnerCode
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
