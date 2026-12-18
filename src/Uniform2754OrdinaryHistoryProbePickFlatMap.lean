import Uniform2754OrdinaryHistoryProbePickLabels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

open Paired Wide.History2754.Witness
variable {G : Type} [Fintype G]

def common (r : H → Choice) (b : H → Run) := openOwners r b
def eligibleLate (b : H → Run) := univ.filter fun j => b j=.dark
def extra (r : H → Choice) (b : H → Run) := eligibleLate b \ common r b

theorem commonSub (r : H → Choice) (b : H → Run) : common r b ⊆ eligibleLate b :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩

theorem blockFirst (r : H → Choice) (b : H → Run) (U : Finset H) :
    openOwners (Witness.block U r) b = common r b \ U := by
  ext i
  unfold common openOwners
  rw [mem_filter,mem_sdiff,mem_filter]
  by_cases h : i ∈ U <;> simp [Witness.block,h]

theorem initialCount (r : H → Choice) (b : H → Run) :
    live8 b = Fintype.card H - (common r b).card - (extra r b).card := by
  have e : live8 b = ((eligibleLate b)ᶜ).card := by
    unfold live8
    congr 1
    ext i
    simp [eligibleLate]
  have sub := commonSub r b
  have := card_le_card sub
  have := card_le_univ (eligibleLate b)
  rw [e,card_compl,extra,card_sdiff_of_subset sub]
  omega

abbrev Named (D E G : Type) (r : H → Choice) (b : H → Run) :=
  Full (D ⊕ E) G (↥(common r b)) (↥(extra r b))

def front (r : H → Choice) (b : H → Run) (x : Named D E G r b) :=
  separate (x.1.trans (Function.Embedding.subtype _))

def back (r : H → Choice) (b : H → Run) (x : Named D E G r b) :=
  x.2.trans (nextSide (common r b) (eligibleLate b))

omit [DecidableEq D] [DecidableEq E] in
theorem labeledOwners (r : H → Choice) (b : H → Run)
    (f : (D ↪ H) → (E ↪ H) → (G ↪ H) → ℚ) :
    (∑ v ∈ available D (common r b),
      ∑ u ∈ available E (openOwners (Witness.block (univ.image v) r) b),
      ∑ t ∈ available G (eligibleLate b),f v u t) =
      ∑ x : Named D E G r b,f (front r b x).1 (front r b x).2 (back r b x) := by
  let S := common r b
  let T := eligibleLate b
  let F := fun y : (Σ _ : D ↪ H,E ↪ H) => ∑ t ∈ available G T,f y.1 y.2 t
  calc
    _ = ∑ y ∈ (available (D ⊕ E) S).image separate,F y := by
      rw [slices,sum_sigma]
      simp only [blockFirst,F,S,T]
    _ = ∑ x ∈ available (D ⊕ E) S,F (separate x) := by rw [sum_image separateInj.injOn]
    _ = _ := by
      have inc (i : H) : i ∈ S ↔ ∃ y : ↥S,Function.Embedding.subtype _ y=i :=
        ⟨fun h => ⟨⟨i,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩
      rw [changeLabels _ inc,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      exact changeLabels _ (sideRange (commonSub r b)) _

#print axioms initialCount
#print axioms labeledOwners
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
