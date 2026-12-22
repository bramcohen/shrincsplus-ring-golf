import Uniform2754IncompleteD1DoubleFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {s : State} {c t : ℕ} {F : ℕ → State → ℚ}

theorem emptyTotal (s : State) (r : Row) (t : ℕ) (a : Bool) (date dist : ℕ) :
    s.total r t a date dist 0 = 0 := by simp [State.total]

theorem activationExpand (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (s : State) (m : Marks) (i next : ℕ) (a : Bool) :
    activationPart price r t f s m i next a =
      directPart price r t f s m next a +
        if i == s.center && oldEnough r t a 8 then
          (([false,true].map fun b => doublePart price r t f s m next a b).sum)
        else 0 := by
  unfold activationPart
  split
  · rename_i empty
    simp [directPart,directCost,doublePart,empty,emptyTotal]
  rfl

theorem activationFactor (h : represents r c F) (flat : uniformAt r t s)
    (price : Price) (m : Marks) (i next : ℕ) (a : Bool) :
    Factors r.width c s.count
      (fun q => activationPart price (atLoad r q) t (F q) s m i next a) := by
  simp only [activationExpand]
  apply (directFactor h flat price m next a).add
  have same (q : ℕ) : oldEnough (atLoad r q) t a 8 = oldEnough r t a 8 := rfl
  simp only [same]
  split
  · exact Factors.list [false,true] (fun b q =>
      doublePart price (atLoad r q) t (F q) s m next a b)
        (fun b _ => doubleFactor h flat price m next a b)
  exact Factors.zero

theorem newFactor (h : represents r c F) (flat : uniformAt r t s)
    (price : Price) (m : Marks) (i mode : ℕ) :
    Factors r.width c s.count (fun q =>
      ((newActions (atLoad r q) t s i mode).map
        (actionCost price (atLoad r q) t (F q) s m mode)).sum) := by
  have same (q : ℕ) : (atLoad r q).last = r.last := rfl
  simp only [activationSum,same]
  split
  · exact Factors.zero
  exact Factors.list [false,true] (fun a q =>
    activationPart price (atLoad r q) t (F q) s m i (i+(mode == 2).toNat) a)
      (fun a _ => activationFactor h flat price m i _ a)

#print axioms newFactor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
