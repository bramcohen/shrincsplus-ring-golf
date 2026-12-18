import Uniform2754ChainWarmProofTraceTicket
import Uniform2754ChainWarmProofPrune
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment
abbrev Packet := ℕ × ℕ
def categoryList (z : ℕ) (L : List Packet) : List Assignment.Block :=
  L.map (fun x => ⟨x.1,(x.2:ℚ)/2048,z⟩)
def size (L : List Packet) := (L.map Prod.fst).sum
def factor (L : List Packet) (a : ℕ) :=
  Assignment.aggregate (categoryList 0 L) (fun i _ => if i = a then 1 else 0)

theorem ageCongr (L : List Packet) (z : ℕ) (f g : Assignment.Eval)
    (h : ∀ a ≤ size L, f a (a*z) = g a 0) :
    Assignment.aggregate (categoryList z L) f =
      Assignment.aggregate (categoryList 0 L) g := by
  induction L generalizing f g with
  | nil => simpa [categoryList,Assignment.aggregate] using h 0 (Nat.zero_le _)
  | cons x L ih =>
    simp only [categoryList,List.map_cons,Assignment.aggregate,Assignment.category]
    apply sum_congr rfl
    intro i hi
    congr 1
    congr 1
    refine ih (fun a b => f (i+a) (i*z+b)) (fun a b => g (i+a) (i*0+b)) ?_
    intro a ha
    have he : i+a ≤ size (x::L) := by
      simp only [size,List.map_cons,List.sum_cons,mem_range] at ha hi ⊢
      omega
    simpa only [add_mul, Nat.mul_zero, zero_add] using h (i+a) he

theorem sumByAge (L : List Packet) (z : ℕ) (f : Assignment.Eval) :
    Assignment.aggregate (categoryList z L) f =
      ∑ a ∈ range (size L + 1), factor L a * f a (a*z) := by
  let F (a i _ : ℕ) := f a (a*z) * (if i=a then (1:ℚ) else 0)
  calc
    _ = ∑ a ∈ range (size L+1), Assignment.aggregate (categoryList 0 L) (F a) := by
      rw [PhysicalSum.ChainRim.aggregateSum]
      apply ageCongr
      intro a ha
      simp [F,Nat.lt_succ_of_le ha]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [mul_comm]
      exact PhysicalSum.ChainRim.aggregateMul (categoryList 0 L) (f a (a*z))
        (fun i _ => if i=a then 1 else 0)

#print axioms sumByAge

theorem appendEq (L M : List Assignment.Block) (f : Assignment.Eval) :
    Assignment.aggregate (L++M) f = Assignment.aggregate L (fun a b =>
      Assignment.aggregate M (fun i j => f (a+i) (b+j))) := by
  induction L generalizing f with
  | nil => simp [Assignment.aggregate]
  | cons x L ih =>
    simp only [List.cons_append,Assignment.aggregate, Assignment.category, ih,add_assoc]

def recent (a h : ℕ) : List Packet := [(h,4),(a-h,2)]
def distant (N a y l : ℕ) : List Packet := [(l,4),(y-l,2),(N-a-y,1)]

theorem splitFive (N a h y l : ℕ) (f : Assignment.Eval) :
    Assignment.aggregate (five N a h y l) f =
      ∑ i ∈ range (size (recent a h)+1),factor (recent a h) i *
        ∑ j ∈ range (size (distant N a y l)+1),factor (distant N a y l) j * f (i+j) i := by
  have e : five N a h y l =
      categoryList 1 (recent a h) ++ categoryList 0 (distant N a y l) := by
    norm_num [five,categoryList,recent,distant]
  rw [e,appendEq,sumByAge]
  apply sum_congr rfl
  intro i _
  rw [sumByAge]
  simp

#print axioms splitFive
