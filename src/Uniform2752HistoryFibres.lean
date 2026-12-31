import Uniform2754OrdinaryHistoryProbePickBandsCohorts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def target (b : ℕ) (g : H → Status) (r : H → Run) :=
  (state b g).advance (live (moved b g r)).card (activations g r) (late b g r)

def arrivals (s z : Counts) := z.lit + z.one - s.lit

theorem recover (valid : Well b g) (mem : r ∈ Wide.available u b g) :
    arrivals (state b g) (target b g r) = activations g r := by
  have bound : (live (moved b g r)).card ≤ (live g).card + (entered g r).card := by
    have sub : live (moved b g r) ⊆ live (moved b g r) ∪ released b (moved b g r) :=
      fun _ h => mem_union.mpr (.inl h)
    refine (card_le_card sub).trans ?_
    rw [allActive valid mem]
    exact card_union_le _ _
  change (live (moved b g r)).card +
    ((live g).card + (entered g r).card - (live (moved b g r)).card) -
    (live g).card = (entered g r).card
  omega

def massTo (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (z : Counts) :=
  ∑ r ∈ Wide.available u b.val g with target b.val g r = z, transition g u b m r

theorem roll_fibres (b : Fin 11) (valid : Well b.val g) (u k a : ℕ)
    (m : Mask) (V : Weight) :
    roll g u k b m (fun j n t =>
      V (b.val+1) (max a n) ((state b.val g).advance j n t)) =
    ∑ z ∈ (Wide.available u b.val g).image (target b.val g),
      massTo g u b m z *
        (if arrivals (state b.val g) z < k then
          V (b.val+1) (max a (arrivals (state b.val g) z)) z else 0) := by
  unfold roll
  rw [← sum_fiberwise_of_maps_to
    (fun r => mem_image_of_mem (target b.val g) (s := Wide.available u b.val g) (a := r))]
  refine sum_congr rfl fun z _ => ?_
  rw [massTo, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨mem,eq⟩ := mem_filter.mp hr
  rw [← eq, recover valid mem] <;> rfl

theorem root_of_fibres {d : Fin 4} {C : RowCost H} {j : Band} {q : ℕ → ℚ}
    (V : Weight) (empty : 0 ≤ q 0)
    (init : ∀ n, 0 < n → n ≤ Fintype.card H → V 0 0 ⟨n,0,0,0⟩ ≤ q n)
    (finish : ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ V 7 a (state 7 g))
    (step : ∀ b : Fin 11, b.val < 7 → ∀ a (g : H → Status), Well b.val g →
      (∑ z ∈ (Wide.available u b.val g).image (target b.val g),
        massTo g u b ∅ z *
          (if arrivals (state b.val g) z < k then
            V (b.val+1) (max a (arrivals (state b.val g) z)) z else 0)) ≤
        V b.val a (state b.val g)) : RootClaim u k d C j q := by
  refine rootClaim ⟨V,empty,init,finish,?_⟩
  intro b hb a g valid
  exact (roll_fibres b valid u k a ∅ V).trans_le (step b hb a g valid)

#print axioms recover
#print axioms roll_fibres
#print axioms root_of_fibres
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
