import Uniform2754OrderedShapeFit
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

def rowsFor (g q f d : ℕ) (M : Policies) : Listings := fun p σ m =>
  (listings d g q f (M d (p.b+p.c+p.d)) m (σ.1+σ.2.1)).filter (fitsShape σ)

theorem openedCount {B : Bin n} (ok : B.available g q f d M z) :
    (participants B.Y.run).card = (chart g d B).w.k + (chart g d B).w.fresh := by
  let x := chart g d B
  have real : x.real g q f d M z := ⟨B,ok,rfl⟩
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp (mem_inter.mp hj).1).2
    exact Lane.noConfusion (a.symm.trans b)
  change (participants x.run).card = x.w.k+x.w.fresh
  rw [participants_eq real,card_union_of_disjoint dis,←WordPrice.centerLen real,
    ←WordPrice.freshLen real]
  simp only [anon,ribbon,List.length_map,Finset.length_sort]

theorem rowsCover (n g q f d : ℕ) (M : Policies) :
    ListsAll n g q f d M (rowsFor g q f d M) := by
  intro z B av
  refine mem_filter.mpr ⟨?_,countsFit av⟩
  change code g d B ∈ listings d g q f (M d (B.P.b+B.P.c+B.P.d)) B.Y.mask
    ((chart g d B).w.k+(chart g d B).w.fresh)
  rw [←openedCount av]
  obtain ⟨u,_,valid,rfl⟩ := av
  exact listingsMem _ valid.2.2.1 valid.2.1

def rates (g q f d : ℕ) (M : Policies) (j : Fin 11) :=
  tableCost (rowsFor g q f d M) j d

theorem supplies (n g q f d : ℕ) (M : Policies) (j : Fin 11) (time : 4*j.val=d) :
    Supplies (n:=n) g q f d M (CarrierSupply.binTable n (rates g q f d M j)) :=
  CarrierSupply.suppliesOf (bind j time _ (rowsCover n g q f d M))

#print axioms supplies
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
