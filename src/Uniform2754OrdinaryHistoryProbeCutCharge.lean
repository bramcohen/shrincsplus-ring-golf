import Uniform2754OrdinaryHistoryProbeHalves
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H]
variable {j n d : ℕ} {k : Fin 3} {r : Ticket}
theorem twoParts (D : X → Claims) (E : Y → Claims) (f : Ticket → X × Y)
    (hd : d ≤ j) (rep : faithful d j D E k r f)
    (U : X → H → ℚ) (V : Y → H → ℚ) (dom : ∀ p,freq f p ≤ outer U V p) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
      grouped (n:=n) U V (before d D) (after d j E) := by
  rw [←byCount _ _ _ _ (beforeSym _ _) (afterSym _ _ _)]
  exact cutAverage U V _ _ f dom (positive d j D E) (passed d j D E k r f hd rep)

def Charge (j : ℕ) (k : Fin 3) (n : ℕ) (r : Ticket) (p : ℚ) :=
  ∃ (d : ℕ) (X Y H : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype H)
    (_ : DecidableEq H) (D : X → Claims) (E : Y → Claims) (f : Ticket → X × Y)
    (U : X → H → ℚ) (V : Y → H → ℚ),
    d ≤ j ∧ faithful d j D E k r f ∧ (∀ z,freq f z ≤ outer U V z) ∧
      grouped (n:=n) U V (before d D) (after d j E) ≤ p

theorem regular (p : Ticket → ℚ) (h : ∀ r,Charge j k n r (p r)) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k * avg p := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro a
  obtain ⟨t,X,Y,H,ix,iy,ih,dh,D,E,f,U,V,ht,rep,dom,fee⟩ := h a
  exact (twoParts D E f ht rep U V dom).trans fee

#print axioms regular
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
