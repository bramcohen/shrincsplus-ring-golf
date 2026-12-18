import Uniform2754SmallDueTenBill
import Uniform2754SmallDueEligible
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r
local notation "E" => Cohorts.eligible 8 (Bands.Cohorts.Early.shape T)
variable {j : Fin n}
private theorem byKeys {I V : Type} [DecidableEq I] [AddCommMonoid V]
    (w : I → ℚ) (z : I → V) (S : Finset I) (lookup : Code → ℚ × V)
    (key : I → Code) (eq : ∀ i ∈ S,(w i,z i) = lookup (key i))
    (ks : List Code) (nodup : ks.Nodup) :
    Split w z (S.filter (fun i => key i ∈ ks))
      (ks.map (fun k => ((S.filter (fun i => key i = k)).card,lookup k))) := by
  induction ks with
  | nil => simp;exact .empty
  | cons k ks ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nodup
    have e : S.filter (fun i => key i ∈ k::ks) =
        S.filter (fun i => key i=k) ∪ S.filter (fun i => key i ∈ ks) := by
      ext i; simp [and_or_left]
    rw [e,List.map_cons]
    refine Split.more ?_ ?_ (ih rest)
    · refine disjoint_left.mpr fun i a b => out ?_
      rw [←(mem_filter.mp a).2]
      exact (mem_filter.mp b).2
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    exact Prod.mk.inj ((eq i m).trans (congrArg lookup h))

def tenFrequency (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice) (k : Code) :=
  ((Cohorts.eligible 8 (Bands.Cohorts.Early.shape (afterwards 7 g defer r))).filter (fun i => code d (g i) = k)).card

def catalogue (f : Code → ℕ) : Histogram := ten.map fun k => (f k,unpack k)

theorem canonical (u : ℕ) (d : Fin 4) (h : Paired.History2754Arrival.domain 7 g) :
    Split (fee8 T u) (unitStats d g r T) E (catalogue (tenFrequency d g r)) := by
  have e : (E).filter (fun i => code d (g i) ∈ ten) = E := by
    apply filter_true_of_mem
    intro j m
    obtain ⟨off,plain⟩ := eligibleStatus m
    apply classified (h j)
    simpa [afterwards,Status.after,plain,Choice.shape] using off
  have a := byKeys (fee8 T u) (unitStats d g r T) E unpack (fun i => code d (g i))
    (fun _ m => priceCode u d m) ten (by decide +kernel)
  rw [e] at a
  exact a
#print axioms canonical
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
