import Alias29ContactsPairRankSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10500

def slotList (start : ℕ) (i : Fin 4) := if i.val<start then [] else slotItems i
theorem menuOrder : ∀ s : Fin 5,
    ((Run.dark :: (activeRuns s.val false ++ activeRuns s.val true)).map Choice.plain) =
    .plain .dark :: (slotList s.val 0 ++ slotList s.val 1 ++ slotList s.val 2 ++ slotList s.val 3)
    := by intro s;fin_cases s <;> rfl
theorem menuSlots (u b : ℕ) :
    (menu .pending u b).map Choice.plain =
      .plain .dark :: (slotList (starts u b) 0 ++ slotList (starts u b) 1 ++
        slotList (starts u b) 2 ++ slotList (starts u b) 3) :=
  menuOrder ⟨starts u b,by unfold starts;split_ifs <;> decide⟩

variable (u b : ℕ) (v : Bool) (t : Quad) (R : ℕ)
def selectedDigit (i : Fin 4) := if i.val<starts u b then 0 else slotDigits b v t R i

theorem slotListValue (i : Fin 4) (a : Bool) :
    ((slotList (starts u b) i).map (sliceNum b .pending (some a) v t R)).sum =
    if a=side i then selectedDigit u b v t R i else 0 := by
  by_cases s : i.val<starts u b
  · simp [slotList,selectedDigit,s]
  by_cases y : a=side i
  · simp [slotList,selectedDigit,slotDigits,s,y]
  simp only [slotList,if_neg s,if_neg y]
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp hr
  simp [sliceNum,rawNum,tagsSlot i w h,y]

def bandDigits (a : Bool) :=
  if a then selectedDigit u b v t R 2 + selectedDigit u b v t R 3
  else selectedDigit u b v t R 0 + selectedDigit u b v t R 1

theorem bandDigitsEq (a : Bool) :
    booth u b (fun _ => false) .pending (some a) v t R none = bandDigits u b v t R a := by
  simp only [booth,offers,menuSlots,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    slotListValue]
  have dark : sliceNum b .pending (some a) v t R (.plain .dark)=0 := by
    simp [sliceNum,rawNum,band,Choice.shape]
  rw [dark]
  have y : side 0 = false ∧ side 1 = false ∧ side 2 = true ∧ side 3 = true := by decide
  cases a <;> simp only [bandDigits,y.1,y.2.1,y.2.2.1,y.2.2.2,if_true,Bool.true_eq_false,
    Bool.false_eq_true,if_false,zero_add,add_zero]
#print axioms bandDigitsEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
