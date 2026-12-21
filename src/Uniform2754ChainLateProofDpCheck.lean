import Uniform2754ChainLateProofDefs
import Uniform2754ChainLateProofGrid
import Uniform2754ChainLateProofMoment
import Uniform2754WorkerProfileCoef

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.Return.OrbitBill (classOf)
open LateCount LateCount.Full
open _root_.Uniform2754.ProfileFit (crow)
noncomputable section

/-- The entry order is recent, high, mid, with mid varying fastest. -/
def numeratorAt (weights : List ℕ) (p : Profile) :=
  weights.getD (8*p.recent + 2*p.high + p.mid) 0

def weightedCoeff (weights : List ℕ) (n d : ℕ) (p : Profile) : ℕ :=
  let w := numeratorAt weights p
  if w = 0 then 0 else w * (crow p n n).getD d 0

def tableMoment (weights : List ℕ) (k : Fin 3) (n j d : ℕ) : ℚ :=
  let a := ∑ p ∈ LateCount.Full.grid n, weightedCoeff weights n d p
  Load.unitCap k * (a : ℚ) / 2^256 * 2 * (degreeScale k.val (j+1) / 2048)^d

def tableDegree (h m : ℕ) : ℕ := if h = 11 ∧ 12 ≤ m then m-2 else m

def tableSizes (n h : ℕ) (c : Fin 9) :=
  (Icc 3 (n+2)).filter (fun m => classOf m = c ∧ tableDegree h m ≤ n)

def tableBill (j : Fin 44) (k : Fin 3) (i : Fin 28) (weights : List ℕ) : ℚ :=
  let n := i.val+1
  let h := span j.val
  ∑ c : Fin 9, if 40 ≤ j.val ∨ c.val + 3 ≤ (if j.val ≤ 35 then min 10 (43-j.val) else 10)
    then 0 else scale k i *
      ((∑ m ∈ tableSizes n h c, (shapeCount h m : ℚ) *
        tableMoment weights k n j.val (tableDegree h m)) * leafFactor n (j.val+1))

def checkDpRow (j : Fin 44) (k : Fin 3) (i : Fin 28) (weights : List ℕ) (ticks : ℕ) : Bool :=
  weights.length == 8*(i.val+2) && decide (tableBill j k i weights ≤ (ticks : ℚ))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
