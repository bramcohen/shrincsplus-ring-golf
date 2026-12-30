import Uniform2752InteriorBandGrouped
import Uniform2752InteriorBandRates

/-! Fixed ordinary inputs and the pre-floor maximum. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandPrice
set_option autoImplicit false

def tenSite (K : Uniform2752InteriorBandRates.Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (g : Grouped) (siteAt : Nat → Nat) :=
  let a := siteAt 0
  let b := siteAt 1
  let c := siteAt 2
  let d := siteAt 3
  let e := siteAt 4
  let f := siteAt 5
  let h := siteAt 6
  let i := siteAt 7
  let j := siteAt 8
  let k := siteAt 9
  let m := mx K.u
  let y := [m a,m b,m k,m (mx j k),m (mx i j),m (mx h i),m (mx f h),
    m (mx e f),m (mx d e),m (mx c d)]
  let r := priceF P g y
  let z := mx (mx (mx (mx (mx (mx (mx (mx (mx (mx 0 a) b) c) d) e) f) h) i) j) k
  (r.1,(r.2,z))

theorem tenSite_eq (K : Uniform2752InteriorBandRates.Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (g : Grouped) (siteAt : Nat → Nat) :
    tenSite K P g siteAt =
      let v := (List.range 10).map siteAt
      let x := v.getD 9 0 :: (List.range 7).map fun i => max (v.getD (8-i) 0) (v.getD (9-i) 0)
      let y := ((v.take 2) ++ x).map (max K.u)
      let r := priceF P g y
      (r.1,(r.2,vmax v)) := by
  unfold tenSite
  dsimp only
  simp only [mx_eq]
  rfl

#print axioms tenSite_eq
end Uniform2752InteriorBandRates
