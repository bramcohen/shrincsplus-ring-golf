import Alias29ContactsPairRankSeats
import Alias29ContactsPairRankRoot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
