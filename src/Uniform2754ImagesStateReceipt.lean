import Uniform2754ImagesStateBillCap
import Uniform2754ImagesStateAPI
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Bases) (r : Request) (a : Table)
def receiptVisit (n k : ℕ) (failed : Bool) (hn : n ≤ 722181) : Visit w where
  base := full _ (fixed_unique w)
  below := limited w k
  offers := indices n hn
  distinct := indices_once _ _
  replay := if failed then none else (indices n hn).getLast?
  accepted := by intro i u;split at u <;> simp_all

def tally : Visit w × Bool :=
  match bill w p x r a with
  | none => (capVisit w,true)
  | some (v,k) =>
    if b : v.1 ≤ 722181 then (receiptVisit w v.1 k v.2 b,v.2)
    else (capVisit w,true)

theorem tally_work (v : ℕ × Bool) (k : ℕ) (e : bill w p x r a = some (v,k)) :
    (tally w p x r a).1.work = k + v.1 ∧ (tally w p x r a).2 = v.2 := by
  obtain ⟨n,b⟩ := billLimits w p x r a v k e
  simp only [tally,e,dif_pos n,Visit.work,receiptVisit,limitedLen,min_eq_left b,indices_len,and_self]

theorem tally_none (e : bill w p x r a = none) :
    (tally w p x r a).1.work = cost (search w) + 722181 ∧ (tally w p x r a).2 = true := by
  simp only [tally,e,cap_work,and_self]

theorem tally_good (h : Draw) (e : ¬exception w p x h) :
    tally w p x r (packets h) = stateVisit w p x r (packets h) := by
  rw [stateVisitGood w p x r h e,tally,billGood w p x r h e]
  dsimp only
  rw [dif_pos (countFits ..)]
  rfl
#print axioms tally_work
#print axioms tally_none
#print axioms tally_good
end
end Uniform2754.Calls.Wire.Opening
