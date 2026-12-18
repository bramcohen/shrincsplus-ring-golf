import Uniform2754ChainRadiusProofPilot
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

namespace PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable (c : Context) (com : c.common = 2) (load : c.load = 3)

def atCard (far : Bool) (tags : List ℕ) := PackedRow.finalPrice c 0 far tags [] []

include com in
theorem cut (far : Bool) (tags : List ℕ)
    (big : (if far then 1 else 2) < tags.length) : atCard c far tags = 0 := by
  have bound : c.common < (input 0 far tags []).length := by
    cases far <;> simp [com,input] at * <;> omega
  unfold atCard PackedRow.finalPrice listPrice
  dsimp only
  split
  · unfold ChainRim.evaluate
    exact sum_eq_zero fun s _ => sum_eq_zero fun r _ =>
      if_neg (fun h => Nat.not_le_of_lt bound h.1)
  rfl

theorem skipFirst : Sparse.empty (rule 3 0) 520 126 500 2 = true := by decide +kernel
theorem skipSecond : Sparse.empty (rule 3 0) 520 126 246 1 = true := by decide +kernel
theorem first : rule 3 0 254 500 = .split 2 := by
  have h : opcode 3 0 254 500 = 2 := by decide +kernel
  simp [rule,h]
theorem second : rule 3 0 254 246 = .split 1 := by
  have h : opcode 3 0 254 246 = 2 := by decide +kernel
  simp [rule,h]

theorem menus :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
    scList (rule 3 0) 521 254 500 (atCard c false) +
    scList (rule 3 0) 521 254 246 (atCard c true) := by
  unfold PackedRow.run
  have a : Ordinary2754.Second.need 3 (Ordinary2754.cap 3) (28+(0:Fin 4).val+1) 512 = 500 := by decide +kernel
  have b : 256-Wave.window 3 (Ordinary2754.cap 3) (36-(28+(0:Fin 4).val+1)) 256-3*2 = 246 := by decide +kernel
  have one (far : Bool) : PackedRow.oneMask c 3 (Ordinary2754.cap 3) 1 (fun _ => 0) 0 {0} ∅ (program 3 0) far = atCard c far := by
    funext tags
    simp [PackedRow.oneMask,earlySlots,Witness.suffix,stackList,PackedRow.fine,History2754.firstLoss,atCard]
  simp only [a,b,one,Nat.sub_zero]
  rfl


include com in
theorem shrink :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
    atCard c false [254,254] / 2 + atCard c true [254] := by
  have a := Sparse.skip skipFirst (g:=fun d => atCard c false (List.replicate 0 254 ++ d))
    (fun l h => cut c com _ _ (by simpa using h))
  have b := Sparse.skip skipSecond (g:=fun d => atCard c false (List.replicate 1 254 ++ d))
    (fun l h => cut c com _ _ (by simp;omega))
  have z := Sparse.skip skipSecond (g:=fun d => atCard c true (List.replicate 0 254 ++ d))
    (fun l h => cut c com _ _ (by simpa using h))
  rw [menus c]
  conv_lhs =>
    lhs; rw [scList]
  conv_lhs =>
    rhs; rw [scList]
  have lower : History2754.lower 254 = 126 := by decide +kernel
  norm_num [first,second,sum_range_succ,lower,Nat.factorial,List.replicate_succ] at a b z ⊢
  rw [a,b,z]
  ring

def two (fees : List (Bool → ℚ)) :=
  rowEval 2 0 0 c.extra 0 c.blocks (fun k => sleepers (c.dark-2) (c.recent-k)) c.active
    (Assignment.coeff (fees.map (padded (earlyK 3 2 0))))
    (duplex [] 0)

include com load in
theorem two_eq (far : Bool) (tags : List ℕ) (h : (input 0 far tags []).length = 2) :
    atCard c far tags = two c (input 0 far tags []) := by
  unfold atCard PackedRow.finalPrice listPrice
  dsimp only [List.reverse_nil]
  have ok : availableCards [] := by simp [availableCards]
  simp only [ok,and_self,if_true,h,ChainRim.evaluate,com,load,List.length_nil,finalRates]
  rw [sum_range_one,sum_range_succ,sum_range_succ,sum_range_one]
  simp [Assignment.feasible,two]


def compact := two c (input 0 false [254,254] []) / 2 + two c (input 0 true [254] [])

include com load in
theorem compact_eq :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) = compact c := by
  rw [shrink c com,two_eq c com load false _ (by rfl),two_eq c com load true _ (by rfl)]
  rfl

#print axioms compact_eq
end PairMenu
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
