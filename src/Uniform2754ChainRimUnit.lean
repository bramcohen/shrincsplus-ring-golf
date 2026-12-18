import Uniform2754ChainRimTariff
import Uniform2754ChainRimLabels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated

variable (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status) (j : H)



def earlyMenu : D ⊕ A.D → Bool → ℚ
  | .inl i => initialMenu d root score A B y (y.1 (.inl i)).val
  | .inr i => menu (A.menu i) earlyUnit

def endMenu (w : ℕ) (i : B.D) (flag : Bool) :=
  if i ∈ Assignment.fresh y then ChainRim.fresh (B.menu i) w flag / 2048
  else menu (B.menu i) lateUnit flag

variable {d A B y g u j} {base : ↥(Assignment.common r b) → ℚ}

theorem offBoth (off : ∀ i,(y.1 i).val ≠ j) :
    j ∉ firstOwners r b y ∧ j ∉ univ.image (Assignment.front r b y).2 := by
  constructor
  · intro hj
    obtain ⟨i,_,eq⟩ := mem_image.mp hj
    exact off (.inl i) eq
  intro hj
  obtain ⟨i,_,eq⟩ := mem_image.mp hj
  exact off (.inr i) eq

theorem earlyAll (h : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (ok : (picks A B).Nonempty) (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (i : D ⊕ A.D) :
    promised d root score A B y u g (y.1 i).val (base (y.1 i)) (earlyMenu d root score A B y i) := by
  cases i with
  | inl i =>
    exact promisedFirst (mem_image.mpr ⟨i,mem_univ _,rfl⟩) ok (h _)
  | inr i =>
    apply promisedEarly _ i rfl ok _ (lo i)
    · intro hit
      obtain ⟨j,_,e⟩ := mem_image.mp hit
      have bad : Sum.inl j = (Sum.inr i : D ⊕ A.D) := y.1.injective (Subtype.ext e)
      contradiction
    change startsAt u (status g r b (y.1 (.inr i)).val) d _
    rw [commonStatus g (y.1 (.inr i)).property]
    exact h _

theorem extraIff (i : B.D) :
    back r b y i ∈ Assignment.extra r b ↔ i ∈ Assignment.fresh y := by
  simp only [Assignment.fresh,mem_filter,mem_univ,true_and]
  change nextSide (Assignment.common r b) (eligibleLate b) (y.2 i) ∈ Assignment.extra r b ↔ _
  cases y.2 i with
  | inl n =>
    exact iff_of_false (fun h => (mem_sdiff.mp h).2 n.property) (by simp)
  | inr n =>
    exact iff_of_true n.property ⟨n,rfl⟩

theorem ticketPrice (w : ℕ) (i : B.D)
    (isFresh : back r b y i ∈ Assignment.extra r b) (ok : (picks A B).Nonempty)
    (price : ∀ t ∈ B.menu i,t.rate u 8 (status g r b (back r b y i)) ≤ (slotUnits w t : ℚ) / 2048)
    (k : ℕ) :
    quoted k (unitFee d root score A B y u g (back r b y i))
      (1,padded k (endMenu A B y w i)) := by
  have off : ∀ a,(y.1 a).val ≠ back r b y i := by
    intro a e
    exact (mem_sdiff.mp isFresh).2 (by rw [←e]; exact (y.1 a).property)
  have pair := offBoth (y:=y) off
  rw [show endMenu A B y w i = (fun flag => ChainRim.fresh (B.menu i) w flag / 2048) by
    funext flag; simp only [endMenu,if_pos ((extraIff (y:=y) i).mp isFresh)]]
  exact freshLate pair.1 pair.2 ok i rfl w price k

#print axioms earlyAll
#print axioms ticketPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
