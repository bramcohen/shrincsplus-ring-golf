import Uniform2752InteriorBandFlagSite
import Uniform2752InteriorBandGuardRuntime

/-! Arrival, guard and front calculations. See InteriorRuntimeSplit2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

open Uniform2752InteriorBandTransport Uniform2752InteriorBandLane

def guardAmount (v : Cache.Donors) (f : Nat) :=
  let row := fun n => if 44 < n then zero10 else take v 11 f (44-n)
  let rows := row 9 :: (List.range 10).map fun i => row (10+i)
  early true rows + joint true (jointPrices true rows) +
    (List.range 6).foldl (fun x k => x + late k (sel (rows.getD (5+k) []))) 0

def guard44 (K : Consts) (I : Inputs) (v : Cache.Donors) (f : Nat) :=
  let b := basic I.u I.q 44
  if b.1 = 0 then 0
  else
    let a := radd b ((I.e + 0 + 2 * I.e), 1)
    let a := if I.j + 10 ≤ 44 ∧ 44 ≤ I.j + 19 then radd a (I.direct.getD (44-I.j) (0,1)) else a
    cdiv (K.u * (a.1 * K.alpha + guardAmount v f * a.2)) (a.2 * K.alpha)

def finishFT (K : Consts) (I : Inputs) (T : Tables) (sel : List (List Nat)) (charges : List (List (Nat × Nat))) : Rates :=
  let arrivals := [1, 3, 5, 7].map fun f => (List.range 44).map fun s => flagSite K I T sel s (s / 4) f
  let guard := [3, 7].map fun f => cdiv (guard44 K I sel f) K.u
  let block := I.j / 4
  let bound := fun f start stop =>
    cdiv (vmax ((List.range (stop - start)).map fun i => flagSite K I T sel (start + i) block f)) K.u
  let cut := 4 * block + 11
  let stop := I.j + (if I.triple then 3 else 10)
  let front := (List.range 8).map fun f => (bound f (I.j + 1) (min stop cut), bound f cut stop)
  ⟨charges, arrivals, front, guard⟩

def finishF (K : Consts) (I : Inputs) (v : Cache.Donors) (charges : List (List (Nat × Nat))) :=
  finishFT K I (bandTables I v) v charges

end Uniform2752InteriorBandRates
