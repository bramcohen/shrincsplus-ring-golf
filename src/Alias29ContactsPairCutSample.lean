import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

variable (k : Fin 3) (n : ℕ)
abbrev Extras := ((Fin n → Event.Other k) × (Fin n → Column)) × Column × Event.Other k
abbrev Sample := Core k × (Fin n → Core k) × Ranks (Fin n) × Extras k n

def reorder : Bucket n × Ticket ≃ Sample k n where
  toFun y :=
    let a := drawAll k (Fin n) y.1
    let z := draw k y.2
    (z.1,a.1,(a.2.1,z.2.1),a.2.2,z.2.2)
  invFun y :=
    ((drawAll k (Fin n)).symm (y.2.1,y.2.2.1.1,y.2.2.2.1),
      (draw k).symm (y.1,y.2.2.1.2,y.2.2.2.2))
  left_inv y := by simp
  right_inv y := by simp

def event (P : Occurrence) (z : Core k) (a : Fin n → Core k)
    (r : Ranks (Fin n)) (e : Extras k n) :=
  let y := (reorder k n).symm (z,a,r,e)
  P k n y.1 y.2
def observedAt (P : Occurrence) (z : Core k) (a : Fin n → Core k) (r : Ranks (Fin n)) :=
  avg (fun e => Masks.ind (event k n P z a r e))
theorem rearrange (P : Occurrence) :
    occurrenceCost P k n = Load.unitCap k * avg (fun z => avg (fun a => avg (observedAt k n P z a))) := by
  unfold occurrenceCost
  rw [avgTimes,←avgProd (f:=fun y : Bucket n × Ticket => Masks.ind (P k n y.1 y.2)),
     avgCongr (reorder k n),avgProd (A:=Core k)]
  simp only [avgProd (A:=Fin n → Core k),avgProd (A:=Ranks (Fin n))]
  rfl

variable (b : ℕ)
def Point (P : Occurrence) (T : Core k → Tail (Fin n)) : Prop :=
  ∀ z a r, let w := routeOf k z
           let p := routeOf k ∘ a
           let flag := request w p b r
           observedAt k n P z a r ≤ T z flag p r
#print axioms rearrange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
