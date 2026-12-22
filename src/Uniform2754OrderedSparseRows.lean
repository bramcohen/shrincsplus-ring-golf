import Uniform2754OrderedReachable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

open CarrierSupply

theorem viaRows {B : Census → CarrierAccept.Shape → ℚ} {S : CarrierAccept.Supply}
    (bound : BinBound (n:=n) g q f d M B)
    (sources : ∀ p : Census,p.load≤n → p∈S.source)
    (upper : ∀ p : Census,p.load≤n → ∀ σ,reachable n p σ → B p σ ≤ rowMass (S.rows p) σ) :
    Supplies (n:=n) g q f d M S := by
  intro w p U live ne
  obtain ⟨t,ht⟩ := ne
  obtain ⟨b,hb,rfl,_⟩ := liveBin (live t ht)
  have low := binLoad hb
  have src := sources _ low
  refine ⟨src,?_⟩
  intro σ
  let V := U.filter fun y => shapeOf y.block=σ
  have sub : V ⊆ strips g q f d M w b.P σ := by
    intro y hy
    obtain ⟨u,hu,eq,rfl⟩ := liveBin (live y (mem_filter.mp hy).1)
    exact mem_strips.mpr ⟨u,⟨hu,eq,(mem_filter.mp hy).2⟩,rfl⟩
  change (∑ y∈V,massOf y.block) ≤ _
  rcases V.eq_empty_or_nonempty with nil | ⟨y,hy⟩
  · rw [nil,sum_empty]
    exact rowMassNN (fun x hx => (S.valid _ src _ hx).2) σ
  obtain ⟨u,⟨hu,eq,hσ⟩,_⟩ := mem_strips.mp (sub hy)
  have reach := binPossible hu
  rw [eq,hσ] at reach
  refine le_trans ?_ (upper _ low σ reach)
  refine le_trans ?_ (weight_le bound b.P σ)
  refine le_trans ?_ (le_sup' (CarrierFinite.total g q f d M b.P σ) (lane_mem w))
  exact sum_le_sum_of_subset_of_nonneg sub fun y h _ => mass_nn h

#print axioms viaRows
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
