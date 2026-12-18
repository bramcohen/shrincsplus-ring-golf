import Uniform2754HighSourceOrbitFirstRoleLabels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {S : Finset Spot}

theorem mapped {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X ↪ Y)
    (r : ℕ) (s : Finset X) (V : Y → ℚ) :
    subsetCost (s.map f) V r = subsetCost s (fun x => V (f x)) r := by
  rw [subsetCost,powersetCard_map,sum_map,subsetCost]
  refine sum_congr rfl fun u _ => ?_
  change (∏ x∈u.map f,V x)=_
  rw [prod_map]

theorem scheduled (a : ↥S ↪ Fin n) (V : ℕ → ℚ) (zero : V 0=0) (r : ℕ) :
    subsetCost univ (fun i => V (stamp (schedule a) i)) r =
      subsetCost S (fun z => V z.1) r := by
  let L := univ.map a
  have no (i : Fin n) (h : i∉L) : schedule a i=none := by
    unfold schedule
    exact dif_neg fun ⟨z,e⟩ => h (mem_map.mpr ⟨z,mem_univ _,e⟩)
  have eq : subsetCost L (fun i => V (stamp (schedule a) i)) r =
      subsetCost univ (fun i => V (stamp (schedule a) i)) r := by
    apply sum_subset (powersetCard_mono (subset_univ L))
    intro T e m
    obtain ⟨i,u,h⟩ := not_subset.mp (show ¬ T ⊆ L from
      fun l => m (mem_powersetCard.mpr ⟨l,(mem_powersetCard.mp e).2⟩))
    apply prod_eq_zero u
    simp [stamp,no i h,zero]
  let val : ↥S ↪ Spot := ⟨Subtype.val,Subtype.val_injective⟩
  have image : univ.map val = S := by ext i;simp [val]
  have exactStamp (z : ↥S) : stamp (schedule a) (a z) = z.val.1 := by
    have m := (scheduleIff a (a z) z.val).mpr ⟨z,rfl,rfl⟩
    simp [stamp,m]
  have q := mapped val r univ (fun z => V z.1)
  rw [image] at q
  rw [←eq,mapped a,q]
  simp_rw [exactStamp]
  rfl

def priceLabels (n t B h : ℕ) (z : Scale) (S : Finset Spot) :=
  (n.descFactorial h:ℚ) +
    ∑ r∈Icc 2 h,(count n h r:ℚ) * subsetCost S (fun x => z.V r x.1) r / discount B t ^ (r-1)

theorem markerPrice (a : ↥S ↪ Fin n) (z : Scale) (zero : ∀ r, z.V r 0=0) (t B h : ℕ) :
    (∑ f : Fin h ↪ Fin n,plain t B (univ.image f)
      (fun r i => z.V r (stamp (schedule a) i))) = priceLabels n t B h z S := by
  rw [injectPrice,countPrice,priceLabels]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [scheduled a (z.V r) (zero r) r]
#print axioms markerPrice
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
