import Uniform2754ChainRadiusProofLateFine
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

namespace LatePair

open PairMenu

def unitLate (e c dark recent : ℕ) (fees : List (Bool → ℚ)) (Y : ℕ → ℚ) :=
  ∑ h ∈ range 3, Assignment.coeff (fees.map (padded (earlyK 3 2 e))) h *
      (((h.choose e * e.descFactorial e * 2 : ℕ) : ℚ) *
        Assignment.dot e Y (Signed.mix (sleepers (dark-2) recent)
          (ChainRim.price c)) (h-e))

theorem sat (c : Context) (h : occupancy c.blocks = 2) (e : ℕ) (fees : List (Bool → ℚ))
    (Y : ℕ → ℚ) :
    rowEval 2 e 0 0 e c.blocks (fun k => sleepers (c.dark-(2+e-e)) (c.recent-k-0)) c.active
        (Assignment.coeff (fees.map (padded (earlyK 3 2 e)))) Y =
      PairMenu.factor c.blocks * unitLate e c.active c.dark (c.recent-ages c.blocks) fees Y := by
  unfold rowEval unitLate
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [exactFull c.blocks _ (by intro a ha k; rw [h] at ha; exact if_neg (by omega))]
  simp [h]
  ring

theorem fullEval (c : Context) (h : occupancy c.blocks = 2) (e : ℕ) (small : e ≤ 2)
    (fees : List (Bool → ℚ)) (Y : ℕ → ℕ → ℚ) :
    ChainRim.evaluate 2 e 2 0 c.dark c.recent c.active c.blocks
        (Assignment.coeff (fees.map (padded (earlyK 3 2 e)))) Y =
      PairMenu.factor c.blocks * unitLate e c.active c.dark (c.recent-ages c.blocks) fees (Y 0) := by
  unfold ChainRim.evaluate
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem e (mem_range.mpr (by omega))]
    · rw [if_pos (by unfold feasible; omega)]
      exact sat c h e fees (Y 0)
    intro r hr he
    exact if_neg (by unfold feasible; omega)
  intro s hs ne
  exact sum_eq_zero fun _ _ => if_neg (by unfold feasible;omega)

#print axioms fullEval

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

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

namespace LatePair
open PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable (c : Context) (com : c.common = 2) (load : c.load = 3)


variable (v : Mask) (b : Fin 4 → ℕ)
def atLate (far : Bool) (tags : List ℕ) :=
  PackedRow.oneMask c 3 (Ordinary2754.cap 3) 1 b 0 {0} v (program 3 0) far tags

include com in
theorem cutLate (far : Bool) (tags : List ℕ)
    (big : (if far then 1 else 2) < tags.length) : atLate c v b far tags = 0 := by
  exact Sparse.maskZero c 3 (Ordinary2754.cap 3) 1 b 0 {0} v (program 3 0) far tags (by cases far <;> simp [com] at * <;> omega)

theorem menusLate :
    PackedRow.run c 3 1 0 b 0 {0} v (program 3 0) =
    scList (rule 3 0) 521 254 500 (atLate c v b false) +
    scList (rule 3 0) 521 254 246 (atLate c v b true) := by
  unfold PackedRow.run
  have a : Ordinary2754.Second.need 3 (Ordinary2754.cap 3) (28+(0:Fin 4).val+1) 512 = 500 := by decide +kernel
  have z : 256-Wave.window 3 (Ordinary2754.cap 3) (36-(28+(0:Fin 4).val+1)) 256-3*2 = 246 := by decide +kernel
  simp only [a,z,Nat.sub_zero]
  rfl

include com in
theorem shrinkLate :
    PackedRow.run c 3 1 0 b 0 {0} v (program 3 0) =
    atLate c v b false [254,254] / 2 + atLate c v b true [254] := by
  have a := Sparse.skip skipFirst (g:=fun d => atLate c v b false (List.replicate 0 254 ++ d))
    (fun l h => cutLate c com v b _ _ (by simpa using h))
  have y := Sparse.skip skipSecond (g:=fun d => atLate c v b false (List.replicate 1 254 ++ d))
    (fun l h => cutLate c com v b _ _ (by simp;omega))
  have z := Sparse.skip skipSecond (g:=fun d => atLate c v b true (List.replicate 0 254 ++ d))
    (fun l h => cutLate c com v b _ _ (by simpa using h))
  rw [menusLate c]
  conv_lhs =>
    lhs; rw [scList]
  conv_lhs =>
    rhs; rw [scList]
  have lower : History2754.lower 254 = 126 := by decide +kernel
  norm_num [PairMenu.first,PairMenu.second,sum_range_succ,lower,Nat.factorial,List.replicate_succ] at a y z ⊢
  rw [a,y,z]
  ring

#print axioms shrinkLate
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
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

namespace LatePair

open PairMenu
theorem aboveLimit (c : Context) (com : c.common=2) (ext : c.extra=0)
    (far : Bool) (ns : List ℕ) (l : Cards) (big : 2<l.length) :
    PackedRow.finalPrice c 0 far ns [] l = 0 := by
  unfold PackedRow.finalPrice listPrice
  dsimp only
  split
  · unfold ChainRim.evaluate
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg ?_
    intro h
    have e := h.2.1
    simp only [List.length_reverse,com,ext,Nat.add_zero] at e
    omega
  rfl

def lateValue (j : ℕ) (fees : List (Bool → ℚ)) (l : Cards) :=
  if l.length ≤ 2 then
    (1 / 2^22 : ℚ) * unitLate l.length j (3-j) (1-j) fees
      (duplex (finalRates (Pilot.actual 0).ctx 2 l.length l.reverse) 0)
  else 0

theorem priceFormula (j : ℕ) (far : Bool) (ns : List ℕ) (l : Cards)
    (short : (input 0 far ns []).length=2) (ok : availableCards l.reverse) :
    PackedRow.finalPrice (Pilot.actual j).ctx 0 far ns [] l =
      lateValue j (input 0 far ns []) l := by
  by_cases h : l.length ≤ 2
  · have ready : availableCards [] := by simp [availableCards]
    have cnt : occupancy (Pilot.actual j).ctx.blocks=2 := by change occupancy (Pilot.actual 0).ctx.blocks=2; decide +kernel
    have fact : PairMenu.factor (Pilot.actual j).ctx.blocks=1/2^22 := by
      have t : PairMenu.factor (Pilot.actual 0).ctx.blocks * 2^22 = ((1:ℕ):ℚ) := by decide +kernel
      change PairMenu.factor (Pilot.actual 0).ctx.blocks=1/2^22
      exact (eq_div_iff (by positivity : (2:ℚ)^22 ≠ 0)).mpr (by simpa using t)
    have aged : (Pilot.actual j).ctx.recent - ages (Pilot.actual j).ctx.blocks = 1-j := by
      change 3-j-Pilot.baseStats .count + Pilot.baseStats .age - ages (Pilot.actual 0).ctx.blocks = 1-j
      rw [show Pilot.baseStats .count = 2 by decide +kernel,
        show Pilot.baseStats .age = 0 by decide +kernel,
        show ages (Pilot.actual 0).ctx.blocks = 0 by decide +kernel]
      omega
    have fr (l' : Cards) : finalRates (Pilot.actual j).ctx 2 l.length l' =
        finalRates (Pilot.actual 0).ctx 2 l.length l' := by cases l' <;> rfl
    unfold PackedRow.finalPrice listPrice lateValue
    dsimp only
    rw [if_pos ⟨ready,ok⟩,List.length_reverse,short,if_pos h]
    have two : (Pilot.actual j).ctx.common=2 := by rfl
    have load : (Pilot.actual j).ctx.load=3 := by rfl
    rw [two,extra,load,fullEval _ cnt _ h,fact,aged,fr]
    rfl
  rw [aboveLimit _ (by rfl) (extra j) _ _ _ (not_le.mp h),lateValue,if_neg h]

#print axioms priceFormula

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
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
open Bands.Cohorts.Early PackedRow
namespace Duty
open Wide.History2754.Draws
namespace LatePair

theorem present {i : Fin 4} {h : ℕ} (hp : h ∈ levelsAt i) : (card i h).Nonempty := by
  rw [←menuHeights] at hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  exact ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩

theorem traceEq (ds : List (Fin 4)) (G H : Cards → ℚ)
    (eq : ∀ l, availableCards l.reverse → G l = H l) : trace ds G = trace ds H := by
  induction ds generalizing G H with
  | nil => exact eq [] (by simp [availableCards])
  | cons i ds ih =>
    have ha : (A i).Nonempty := present (by fin_cases i <;> decide +kernel)
    have hb : (B i).Nonempty := present (by fin_cases i <;> decide +kernel)
    rw [trace,trace]
    apply congrArg₂ (· + ·)
    · exact ih _ _ (fun l hl => eq _ (by
        simp [availableCards] at hl ⊢
        intro t ht
        rcases ht with ht|rfl
        · exact hl _ ht
        exact ha))
    apply congrArg (fun z : ℚ => z / 2)
    exact ih _ _ (fun l hl => eq _ (by
      simp [availableCards] at hl ⊢
      intro t ht
      rcases ht with ht|rfl
      · exact hl _ ht
      exact hb))

theorem feeEq (j : ℕ) (v : Mask) (b : Fin 4 → ℕ) (far : Bool) (ns : List ℕ)
    (short : (input 0 far ns []).length=2) :
    atLate (Pilot.actual j).ctx v b far ns =
      trace (slots (fun i => i ∈ v)) (lateValue j (input 0 far ns [])) := by
  have start : earlySlots {0} 0 [0,1,2,3] = [] := by simp [earlySlots,Witness.suffix]
  unfold atLate PackedRow.oneMask
  rw [start,stackList]
  exact (squash (fun i => i ∈ v) (PackedRow.finalPrice (Pilot.actual j).ctx 0 far ns [])
    (aboveLimit _ (by rfl) (extra j) far ns)).trans (traceEq _ _ _ (fun l hl =>
      priceFormula j far ns l short hl))

def value (j : ℕ) (ds : List (Fin 4)) :=
  trace ds (lateValue j (input 0 false [254,254] [])) / 2 +
  trace ds (lateValue j (input 0 true [254] []))

theorem menuEq (j : ℕ) (v : Mask) :
    menuPrice 0 {0} Pilot.startG Pilot.choiceR v 0 j =
      max 0 (value j (slots (fun i => i ∈ v))) := by
  have eq : menuPrice 0 {0} Pilot.startG Pilot.choiceR v 0 j =
      max 0 ((Pilot.actual j).bill 3 0 {0} v (program 3 0)) := by
    simp only [menuPrice,Pilot.actual,Pilot.baseStats,Pilot.afterT,Prod.snd_zero,tsub_zero]
  have wh : (Pilot.actual j).withheldCount = 0 := by
    change (∑ x,withheld 0 (Pilot.choiceR x)) = 0
    refine sum_eq_zero fun i _ => ?_
    fin_cases i <;> rfl
  have lim : (Pilot.actual j).limit=1 := by change (Pilot.actual 0).limit=1;decide +kernel
  rw [eq,Cell.bill,wh,lim,shrinkLate _ (by rfl),feeEq _ _ _ false _ (by rfl),
    feeEq _ _ _ true _ (by rfl)]
  rfl

#print axioms menuEq

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
