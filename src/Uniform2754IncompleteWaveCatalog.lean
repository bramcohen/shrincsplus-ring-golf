import Uniform2754IncompleteWaveBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
variable {ι : Type} {k : Fin 3} {B : ℕ}

structure Catalog (ι : Type) (k : Fin 3) (n B : ℕ) where
  own : ι → Finset (Fin n)
  late : ι → Finset (Fin n)
  item : ι → Offer n
  actual : ι → Prop
  valid : ∀ i, actual i → (own i).Nonempty ∧ late i ⊆ own i ∧
    (item i).Valid B (own i) (late i)
  cover : ∀ z : Bucket n × Ticket, Event.regular k z.1 z.2 →
    ∃ A : Finset ι, (∀ i ∈ A, actual i ∧ (item i).fits k B (own i) z) ∧
      1 ≤ ∑ i ∈ A, (item i).weight

namespace Catalog
variable (c : Catalog ι k n B)

def Paid := ∀ (A : Finset ι) (s L : Finset (Fin n)),
  (∀ i ∈ A, c.actual i ∧ c.own i = s ∧ c.late i = L) →
    (∑ i ∈ A, (c.item i).amount s) ≤ (bill B (s.card-L.card) L.card : ℚ)

theorem pool :
    ∃ D : Finset ι, (∀ i ∈ D, c.actual i) ∧
      ∀ z : Bucket n × Ticket, Event.regular k z.1 z.2 →
        1 ≤ ∑ i ∈ D, ((c.item i).weight : ℚ) * Masks.ind ((c.item i).fits k B (c.own i) z) := by
  have pick (z : Bucket n × Ticket) : ∃ A : Finset ι, (∀ i ∈ A, c.actual i) ∧
      (Event.regular k z.1 z.2 → (∀ i ∈ A, (c.item i).fits k B (c.own i) z) ∧
        1 ≤ ∑ i ∈ A, (c.item i).weight) := by
    by_cases r : Event.regular k z.1 z.2
    · obtain ⟨A,h,m⟩ := c.cover z r
      exact ⟨A,fun i hi => (h i hi).1,fun _ => ⟨fun i hi => (h i hi).2,m⟩⟩
    exact ⟨∅,by simp,fun h => (r h).elim⟩
  choose A h using pick
  let _ : DecidableEq ι := Classical.typeDecidableEq _
  refine ⟨univ.biUnion A,?_,?_⟩
  · intro i hi
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hi
    exact (h z).1 i hz
  intro z reg
  obtain ⟨fit,m⟩ := (h z).2 reg
  have sub : A z ⊆ univ.biUnion A := fun _ hi => mem_biUnion.mpr ⟨z,mem_univ _,hi⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · unfold Masks.ind
    have a : (1 : ℚ) ≤ ∑ i ∈ A z, ((c.item i).weight : ℚ) := by exact_mod_cast m
    exact a.trans (le_of_eq (sum_congr rfl fun i hi => by rw [if_pos (fit i hi),mul_one]))
  intro i _ _
  unfold Masks.ind
  split <;> positivity

theorem book (pay : c.Paid) : Nonempty (Book ι k n B) := by
  obtain ⟨D,h,m⟩ := c.pool
  let rows := fun s => D.filter fun i => c.own i = s
  let ids := fun s L => (rows s).filter fun i => c.late i = L
  have mem (s L) (i) (hi : i ∈ ids s L) : c.actual i ∧ c.own i = s ∧ c.late i = L := by
    obtain ⟨r,d⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_filter.mp r
    exact ⟨h i a,b,d⟩
  refine ⟨⟨ids,c.item,?_,?_,fun s _ L _ => pay _ _ _ (mem s L)⟩⟩
  · intro s _ L _ i hi
    obtain ⟨a,rfl,rfl⟩ := mem s L i hi
    exact (c.valid i a).2.2
  intro z reg
  refine (m z reg).trans ?_
  have maps (i) (hi : i ∈ D) : c.own i ∈ liveOwners n :=
    mem_filter.mpr ⟨mem_univ _,(c.valid i (h i hi)).1⟩
  rw [←sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun s _ => ?_
  have later (i) (hi : i ∈ rows s) : c.late i ∈ s.powerset := by
    obtain ⟨a,rfl⟩ := mem_filter.mp hi
    exact mem_powerset.mpr (c.valid i (h i a)).2.1
  change ∑ i ∈ rows s, ((c.item i).weight : ℚ) * Masks.ind ((c.item i).fits k B (c.own i) z) ≤ _
  rw [←sum_fiberwise_of_maps_to later]
  exact le_of_eq (sum_congr rfl fun L _ => sum_congr rfl fun i hi => by rw [(mem s L i hi).2.1])

#print axioms book
end Catalog
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
