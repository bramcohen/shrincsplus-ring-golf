import RetainYoung2752
import Uniform2754ChainWarmProofTraceLight

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

abbrev Config := WarmCore.Intake.Light.Setup

def mass (s : Config) (j : Nat) (w : State) :=
  s.state j w.k w.x w.y w.z w.tx w.ty w.tz + s.old j w.k

def stageUnit (u q b : Nat) :=
  (den u b)^q * (8 * (16 * Alias29.FastRows.radix b)^(q+1) * 1)

def plan (s : Config) :=
  directPlan s.u s.q (stageUnit s.u s.q) (fun b => youngList s.u b s.q (mass s (b-1)))

def initial (s : Config) (F : Price) :=
  let q := s.q
  add (fun k => add (fun x => add (fun y => add (fun z =>
    add (fun a => add (fun b => add (fun c =>
      let w : State := ⟨k,x,y,z,a,b,c⟩
      pay (mass s 6 w) (F false false w)) (min z 1+1)) (min y 1+1)) (min x 1+1))
      (q-k-x-y+1)) (q-k-x+1)) (q-k+1)) (q+1)

def score (s : Config) (F : Bool → Price) :=
  initial s (F true) + value (priceAt (F false)) (replay (plan s) 7)

end RetainPacked2752
