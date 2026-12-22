import Uniform2754OrderedSparseRows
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

def simplex (n : ℕ) : List Census :=
  (List.range (n+1)).flatMap fun k =>
  (List.range (n-k+1)).flatMap fun a =>
  (List.range (n-(k+a)+1)).flatMap fun b =>
  (List.range (n-(k+a+b)+1)).flatMap fun c =>
  (List.range (n-(k+a+b+c)+1)).map fun l => ⟨k,a,b,c,l⟩

theorem simpleMem (low : p.load ≤ n) : p ∈ simplex n := by
  obtain ⟨k,a,b,c,l⟩ := p
  simp only [Census.load] at low
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩⟩⟩⟩⟩

variable (B : Census → CarrierAccept.Shape → ℚ)

def activeRows (n : ℕ) (p : Census) :=
  (candidates n p).filter fun σ => decide (shapeValid σ ∧ 0 < B p σ)

def sparse (n : ℕ) : CarrierAccept.Supply where
  source := simplex n
  rows p := (activeRows B n p).map fun σ => (σ,max (B p σ) 0)
  valid := by
    intro p _ r hr
    obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hr
    have v := (of_decide_eq_true (List.mem_filter.mp hσ).2).1
    exact ⟨⟨v.1,v.2.1,v.2.2,zero_le_one,zero_le_one⟩,le_max_right _ _⟩

theorem sparseSupplies (bound : BinBound (n:=n) g q f d M B) :
    Supplies (n:=n) g q f d M (sparse B n) := by
  refine viaRows bound (fun _ low => simpleMem low) ?_
  intro p low σ reach
  by_cases pos : 0<B p σ
  · have hit : σ∈activeRows B n p :=
      List.mem_filter.mpr ⟨listed reach,decide_eq_true ⟨reach.1,pos⟩⟩
    exact (le_max_left _ _).trans (rowMassGe (m:=fun τ => max (B p τ) 0)
      (fun _ => le_max_right _ _) hit)
  exact (not_lt.mp pos).trans
    (rowMassNN (fun x hx => ((sparse B n).valid p (simpleMem low) x hx).2) σ)

#print axioms sparseSupplies
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
