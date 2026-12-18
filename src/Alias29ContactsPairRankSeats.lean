import Alias29ContactsPairRankProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

def slotItems (i : Fin 4) := (inRuns i.val).map Choice.plain
theorem tagsSlot : ∀ i : Fin 4, ∀ r ∈ slotItems i,
    band .pending r = some (side i) := by decide

theorem splitItems : ∀ i : Fin 4,
    Choice.reserved i.val false true =
    Choice.muted i.val false false :: (slotItems i).drop 2 := by decide

theorem reservedSum (i : Fin 4) (f : Choice → ℕ) :
    ∑ x, ((Choice.reserved i.val false x).map f).sum =
    f (.muted i.val false false) + ((slotItems i).map f).sum := by
  rw [Fintype.sum_bool,splitItems]
  change (f (.muted i.val false false) + _)+
    (f (.plain (.visit i.val))+(f (.plain (.send i.val))+0)) =
    _ + (f (.plain (.visit i.val))+(f (.plain (.send i.val))+_))
  simp only [slotItems,inRuns,List.map_cons,List.drop_succ_cons,List.drop_zero]
  ring

variable (b : ℕ) (v : Bool) (t : Quad) (R : ℕ)
def slotDigits (i : Fin 4) :=
  ((slotItems i).map (sliceNum b .pending (some (side i)) v t R)).sum

theorem silentPrice (i : Fin 4) (x y : Bool) (h : ∀ j,t j≤cap b+1) :
    sliceNum b .pending (some (side i)) v t R (.muted i.val x y) =
      (if x then 64 else 16)*radix b := by
  rw [sliceNum,oneFast b t h]
  cases x <;> simp [rawNum,band,Status.live,Choice.shape,Choice.radius,Choice.run,Run.first,side,
    Run.atom,stayNum,Run.atSlot,Event.live,readily,noSpan]
  all_goals by_cases e : 3=i.val <;> simp [e,Event.live]
  all_goals intro ne; exact (ne (by rfl)).elim
#print axioms silentPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
