import Uniform2754OrdinaryHistoryProbeThrough
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Debt
variable {n : ℕ} (j : ℕ) (k : Fin 3) (x : Routes n) (i : Fin 11)
def owed := ∀ d,slotTime i d=j → firstSuccess k j x

theorem validity (p : Panel n i) :
    validWord j k (skeleton x) i (fun d => localWin k (skeleton x) i d p) ↔
    owed j k x i ∧ blockPass k j (skeleton x) i p := by
  rw [validWord,owed,blockPass,←forall_and]
  apply forall_congr'
  intro d
  simp only [backed,firstSuccess,atSlot,inherited,directAt]
  by_cases h : slotTime i d=j
  · simp only [h,if_true,le_refl]
    tauto
  simp only [h,if_false]
  tauto

theorem allOwed (hj : j<44) :
    (∀ b,owed j k x b) ↔ firstSuccess k j x := by
  constructor
  · intro h
    exact h ⟨j/4,by omega⟩ ⟨j%4,by omega⟩ (by simp only [slotTime];omega)
  exact fun h _ _ _ => h

def transfer (f : Pending → ℚ) (a : Pending) :=
  avg fun p => advance j k (skeleton x) i (fun d => localWin k (skeleton x) i d p) f a

def charge :=
  Masks.ind (owed j k x i) * rankFactor k j (skeleton x) i

def rest (t : ℕ) (c : ℚ) (a : Pending) :=
  Masks.ind (paid (Event.tapes k (skeleton x).1) t a) * c

theorem transferRate (c : ℚ) :
    transfer j k x i (rest k x (4*i.val+4) c) =
    rest k x (4*i.val) (charge j k x i * c) := by
  funext a
  have r (u v : Prop) : Masks.ind (u ∧ v) = Masks.ind u * Masks.ind v := by
    by_cases h : u <;> by_cases l : v <;> simp [Masks.ind,h,l]
  unfold transfer rest charge rankFactor
  simp_rw [advancePrice,validity,r,mul_comm _ c]
  rw [avgTimes,avgTimes,avgTimes]

theorem totalCharge (hj : j < 44) :
    (∏ b,charge j k x b) = routeInside k j x := by
  simp only [charge,prod_mul_distrib,←Masks.allProduct (fun b => owed j k x b),allOwed j k x hj]
  rfl

#print axioms totalCharge
#print axioms transferRate
end Debt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
