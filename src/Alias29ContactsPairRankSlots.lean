import Alias29ContactsPairRankSeats
import Alias29ContactsPairRankProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12500
section
variable (b : ℕ) (t : Quad) (R : ℕ)
def exitSpan (i j : ℕ) :=
  if readily b t j then 2^(3-j+i)*spanCount b t i j else 0
def closeSpan (i : ℕ) := 2^i*spanCount b t i 4*R
def centerDigits :=
  exitSpan b t 0 0 + exitSpan b t 0 1 + exitSpan b t 0 2 + exitSpan b t 0 3 + closeSpan b t R 0

theorem startPay (v : Bool) (j : ℕ) (a : j<4) (h : ∀ i,t i≤cap b+1) :
    sliceNum b .centered none v t R (.plain (.initial j)) = exitSpan b t 0 j := by
  rw [sliceNum,oneFast b t h]
  have z : ¬ (3:ℕ)<j := by omega
  simp [rawNum,band,Status.live,Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,Run.streak,
    stayNum,Run.atSlot,Event.live,exitSpan,show j ≠ 4 by omega,z,mul_ite]
  by_cases e : 3=j <;> simp [e,Event.live]
theorem startKeep (v : Bool) (h : ∀ i,t i≤cap b+1) :
    sliceNum b .centered none v t R (.plain (.initial 4)) = closeSpan b t R 0 := by
  rw [sliceNum,oneFast b t h]
  simp [rawNum,band,Status.live,Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,Run.streak,
    stayNum,Run.atSlot,Event.live,closeSpan,readily]
theorem centerDigitsEq (u : ℕ) (v : Bool) (h : ∀ i,t i≤cap b+1) :
    booth u b (fun _ => false) .centered none v t R none = centerDigits b t R := by
  have p : menu .centered u b =
      [.initial 0,.initial 1,.initial 2,.initial 3,.initial 4] := rfl
  simp only [booth,offers,p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    centerDigits,startKeep b t R v h]
  rw [startPay b t R v 0 (by decide) h,startPay b t R v 1 (by decide) h,startPay b t R v 2 (by decide) h,startPay b t R v 3 (by decide) h]
  simp [add_assoc]
#print axioms centerDigitsEq
end

section
variable (b : ℕ) (v : Bool) (t : Quad) (R : ℕ)
def slotFee (i : Fin 4) (r : Run) :=
  sliceNum b .pending (some (side i)) v t R (Choice.plain r)
def feeVisitor (i : Fin 4) := if readily b t i.val then 16*radix b else 0
def feeSender (i : Fin 4) := if v then 0 else 32*spanCount b t i.val (i.val+1)
def feeJoin (i : Fin 4) (j : ℕ) := if j=4 then closeSpan b t R (i.val+1)
  else exitSpan b t (i.val+1) j

theorem visitor (i : Fin 4) (h : ∀ j,t j≤cap b+1) :
    slotFee b v t R i (.visit i.val) = feeVisitor b t i := by
  have e : band .pending (.plain (.visit i.val)) = some (side i) := by rfl
  rw [slotFee,sliceNum,oneFast b t h,rawNum,if_pos e.symm]
  by_cases z : 3=i.val <;> simp [Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,
    stayNum,Run.atSlot,z,Event.live,noSpan,feeVisitor,mul_ite]
theorem sender (i : Fin 4) (h : ∀ j,t j≤cap b+1) :
    slotFee b v t R i (.send i.val) = feeSender b v t i := by
  have e : band .pending (.plain (.send i.val)) = some (side i) := by rfl
  rw [slotFee,sliceNum,oneFast b t h,rawNum,if_pos e.symm]
  cases v <;> by_cases z : 3=i.val <;> simp [Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,
    stayNum,Run.atSlot,z,Event.live,readily,feeSender,show 4≠i.val by omega]
theorem joinFee (i : Fin 4) (j : ℕ) (y : i.val<j) (w : j≤4) (h : ∀ j,t j≤cap b+1) :
    slotFee b v t R i (.joins i.val j) = feeJoin b t R i j := by
  have e : band .pending (.plain (.joins i.val j)) = some (side i) := by rfl
  rw [slotFee,sliceNum,oneFast b t h,rawNum,if_pos e.symm]
  have z : ¬ (3 < i.val) := by omega
  by_cases q : j=4
  · subst j
    by_cases l : 3=i.val <;> simp [Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,Run.streak,
      stayNum,Run.atSlot,l,z,Event.live,readily,feeJoin,closeSpan,show 4≠i.val by omega]
  have a : ¬ (3<j) := by omega
  have c : 3 ≠ i.val := by omega
  by_cases l : 3=j <;> simp [Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,Run.streak,
    stayNum,Run.atSlot,c,z,l,q,a,not_lt_of_ge y.le, ne_of_gt y,Event.live,feeJoin,exitSpan,mul_ite]
#print axioms joinFee
end

def after (i : Fin 4) : List ℕ :=
  match i.val with
  | 0 => [1,2,3,4]
  | 1 => [2,3,4]
  | 2 => [3,4]
  | _ => [4]

theorem afterStreaks : ∀ i : Fin 4, streaks (i.val+1)=after i := by decide
theorem validAfter : ∀ i : Fin 4, ∀ j ∈ after i, i.val<j ∧ j≤4 := by decide

variable (b : ℕ) (v : Bool) (t : Quad) (R : ℕ)
def offAmount (i : Fin 4) :=
  feeVisitor b t i + (feeSender b v t i + ((after i).map (feeJoin b t R i)).sum)
theorem offAmountEq (h : ∀ j,t j≤cap b+1) (i : Fin 4) :
    slotDigits b v t R i = offAmount b v t R i := by
  rw [slotDigits,slotItems,List.map_map]
  change ((inRuns i.val).map (slotFee b v t R i)).sum = _ 
  rw [inRuns,afterStreaks,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
    visitor _ _ _ _ _ h,sender _ _ _ _ _ h,offAmount]
  congr 2
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j w
  exact joinFee b v t R i j (validAfter i j w).1 (validAfter i j w).2 h
#print axioms offAmountEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
