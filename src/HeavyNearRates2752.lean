import HeavyNearCover2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open PhysicalRanks
variable (v : Data) (X : Bits 7) (t : ℕ)

def baseRate : Option (Fin 6) → ℚ
  | none => mass v 0
  | some m => if zeros X (m.val+1) then mass v m.succ / 2 else 0

def forcedRate (m : Fin 6) :=
  if j+m.val+1 = t then baseRate v X (some m) else 0

def freeRate (w : FreeKey) :=
  if j+w.2.val+1 = t then (if firstOne X w.2.val then mass v w.1.succ else 0) else 0

theorem baseRate_sum : (∑ w, baseRate v X w) = baseAt v X := by
  rw [Fintype.sum_option]
  rfl

theorem forcedRate_sum : (∑ w, forcedRate j v X t w) = forceAt v j t X := rfl

theorem freeRate_sum : (∑ w, freeRate j v X t w) = freeAt v j t X := by
  unfold FreeKey
  rw [Fintype.sum_sigma,freeAt]
  refine sum_congr rfl fun m _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun i => if j+i+1 = t then
    (if firstOne X i then mass v m.succ else 0) else 0) _

theorem baseRate_nn (w : Option (Fin 6)) : 0 ≤ baseRate v X w := by
  cases w
  · simp only [baseRate,mass]; positivity
  simp only [baseRate,mass]
  split <;> positivity

theorem forcedRate_nn (w : Fin 6) : 0 ≤ forcedRate j v X t w := by
  unfold forcedRate
  split
  · exact baseRate_nn _ _ _
  exact le_rfl

theorem freeRate_nn (w : FreeKey) : 0 ≤ freeRate j v X t w := by
  unfold freeRate mass
  split_ifs <;> positivity
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.baseRate_sum
#print axioms MarkerTerms.NearArc.forcedRate_sum
#print axioms MarkerTerms.NearArc.freeRate_sum
#print axioms MarkerTerms.NearArc.baseRate_nn
#print axioms MarkerTerms.NearArc.forcedRate_nn
#print axioms MarkerTerms.NearArc.freeRate_nn
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
